import asyncio, os, time, random, math, secrets, json, io, sys, base64
from pathlib import Path
from functools import lru_cache
from collections import deque
from aiohttp import web
import qrcode

TEAMS=['RED','BLUE','GREEN','YELLOW','PURPLE','ORANGE','PINK','CYAN','WHITE','BLACK']
COLORS=['#e85b59','#629cfc','#60c895','#edc15d','#b58af5','#f18d4e','#e68cb1','#66d9de','#dddfe7','#8d96a8']
THEMES=['WARD 09','SUBLEVEL 4','ASHEN HOTEL','THE MORGUE','BLACKSITE']
N=31
ENEMY_TYPES=['doctor','worker','suit','spirit','mutant']
ENEMY_LABELS={'doctor':'DOCTOR','worker':'WORKER','suit':'HOTEL GHOST','spirit':'MORGUE SPIRIT','mutant':'MUTANT'}
INITIAL_ENEMIES=7
MAX_ENEMIES=10
CALL_COOLDOWN=20
CALL_DURATION=3
BREAK_DURATION=1.2
COUNTDOWN_SECONDS=5
SPRINT_DURATION=4
SPRINT_COOLDOWN=15
SPRINT_SPEED=5.2
LOST_TIMEOUT=10
SIGHT_RANGE=8
PLAYER_VISION=3.4
PLAYER_VISION_BOOST=5.8
LIGHT_DURATION=15
PUSH_RANGE=1.65
PUSH_COOLDOWN=20
PUSH_LOCK=1.0
PUSH_DISTANCE=4.0
PUSH_SPEED=10.0
PUSH_STUN=1.5
RAID_WARNING=3.0
RAID_SPEED=18.0
RAID_HALF_WIDTH=0.9
DIR=[(1,0),(-1,0),(0,1),(0,-1)]
def maze(seed):
    r=random.Random(seed); g=[[1]*N for _ in range(N)]; g[1][1]=0; stack=[(1,1)]
    while stack:
        x,y=stack[-1]; ns=[(x+2*a,y+2*b,a,b) for a,b in DIR if 0<x+2*a<N-1 and 0<y+2*b<N-1 and g[y+2*b][x+2*a]]
        if not ns: stack.pop(); continue
        xx,yy,a,b=r.choice(ns); g[y+b][x+a]=g[yy][xx]=0; stack.append((xx,yy))
    for _ in range(28):
        x,y=r.randrange(2,N-2),r.randrange(2,N-2)
        if (g[y][x-1]==0 and g[y][x+1]==0) or (g[y-1][x]==0 and g[y+1][x]==0): g[y][x]=0
    return g
def distances(g,src):
    d={src:0}; q=deque([src])
    while q:
        x,y=q.popleft()
        for a,b in DIR:
            p=x+a,y+b
            if 0<=p[0]<N and 0<=p[1]<N and not g[p[1]][p[0]] and p not in d:
                d[p]=d[x,y]+1;q.append(p)
    return d
ITEM_LIMIT=32
ITEM_RESPAWN_SECONDS=5
TRAP_START_GRACE=5
ITEM_GOOD_CHANCE=0.51
GOOD_ITEM_TYPES=(0,1,2,6,7)
GOOD_ITEM_WEIGHTS=(6,4,5,1,2)
TRAP_ITEM_TYPES=(4,5)
TRAP_ITEM_WEIGHTS=(1,1)
def roll_item_kind(rng):
    if rng.random()<ITEM_GOOD_CHANCE:
        return rng.choices(GOOD_ITEM_TYPES,weights=GOOD_ITEM_WEIGHTS,k=1)[0]
    return rng.choices(TRAP_ITEM_TYPES,weights=TRAP_ITEM_WEIGHTS,k=1)[0]
def make_map(i):
    g=maze(20261214+i*879); cells=[(x,y) for y in range(N) for x in range(N) if not g[y][x]]
    # Distinct exit coordinates for every competition and training layout.
    # Odd interior coordinates are connected floor cells in the maze generator.
    exit_anchors=[(1,1),(29,1),(29,29),(1,29),(15,29),(29,15),(15,1),(1,15),(9,29),(29,9)]
    anchor=exit_anchors[i%len(exit_anchors)]
    e=min(cells,key=lambda p:abs(p[0]-anchor[0])+abs(p[1]-anchor[1]))
    d=distances(g,e); r=random.Random(974+i); pool=[p for p in cells if d[p]>=24]; r.shuffle(pool)
    starts=[]
    for p in pool:
        if all(abs(p[0]-q[0])+abs(p[1]-q[1])>=7 for q in starts): starts.append(p)
        if len(starts)==7:break
    assert len(starts)==7
    items=[p for p in cells if p not in starts and p!=e]; r.shuffle(items)
    # Reserve one directly visible pickup per spawn, then distribute the remaining pickups normally.
    reserved=[]
    for sx,sy in starts:
        candidates=[p for p in items if p not in reserved and ((p[0]==sx and 1<=abs(p[1]-sy)<=3 and all(not g[y][sx] for y in range(min(sy,p[1]),max(sy,p[1])+1))) or (p[1]==sy and 1<=abs(p[0]-sx)<=3 and all(not g[sy][x] for x in range(min(sx,p[0]),max(sx,p[0])+1))))]
        if candidates:reserved.append(max(candidates,key=lambda p:abs(p[0]-sx)+abs(p[1]-sy)))
    items=reserved+[p for p in items if p not in reserved]
    # Independently roll each pickup 51/49. Teams paired on this maze share
    # the same generated layout, preserving fair and identical conditions.
    loot_rng=random.Random()
    items=items[:ITEM_LIMIT]
    placed=[]
    for p in items:
        placed.append({'x':p[0]+.5,'y':p[1]+.5,'kind':roll_item_kind(loot_rng)})
    return {'grid':g,'exit':[e[0]+.5,e[1]+.5],'starts':[[x+.5,y+.5] for x,y in starts],'items':placed,'theme':THEMES[i%5]}
MAPS=[make_map(i) for i in range(5)]
PRACTICE_MAPS=[make_map(i+5) for i in range(5)]
PRACTICE_MAP=PRACTICE_MAPS[0]
def clone(v):return json.loads(json.dumps(v))
def ray_stop(g,x,y,dx,dy,limit):
    cx,cy=math.floor(x),math.floor(y)
    def blocked(a,b):return not (0<=b<len(g) and 0<=a<len(g[b])) or bool(g[b][a])
    if blocked(cx,cy):return 0
    sx=1 if dx>0 else -1;sy=1 if dy>0 else -1
    tx=((cx+1 if sx>0 else cx)-x)/dx if abs(dx)>1e-10 else math.inf
    ty=((cy+1 if sy>0 else cy)-y)/dy if abs(dy)>1e-10 else math.inf
    stepx=abs(1/dx) if abs(dx)>1e-10 else math.inf
    stepy=abs(1/dy) if abs(dy)>1e-10 else math.inf
    while min(tx,ty)<=limit:
        if abs(tx-ty)<1e-8:
            if blocked(cx+sx,cy) or blocked(cx,cy+sy) or blocked(cx+sx,cy+sy):return max(0,tx)
            cx+=sx;cy+=sy;tx+=stepx;ty+=stepy
        elif tx<ty:
            cx+=sx
            if blocked(cx,cy):return max(0,tx)
            tx+=stepx
        else:
            cy+=sy
            if blocked(cx,cy):return max(0,ty)
            ty+=stepy
    return limit
def line_of_sight(g,a,b,limit=SIGHT_RANGE):
    dx=b['x']-a['x'];dy=b['y']-a['y'];d=math.hypot(dx,dy)
    if d>limit:return False
    return d<1e-9 or ray_stop(g,a['x'],a['y'],dx/d,dy/d,d)>=d-1e-8
def chase_speed(seconds):return min(4.15,1.55+max(0,seconds)*.17)
class Arena:
    def __init__(self):
        self.players={};self.sockets={};self.assignment=[None]*len(TEAMS);self.last_map=None;self.records={};self.active=None;self.phase='lobby';self.start=0;self.world=None;self.mobs=[];self.tick=0;self.winner=None;self.next_mob=0;self.calls=[];self.broadcast={'mode':'auto','slot':None};self.lights_on=False;self.round_id=None;self.round_serial=0;self.relocations=0;self.raid=None;self.item_queue=[]
    def counts(self,t):return sum(p['team']==t for p in self.players.values())
    def new(self,name,t,cpu=False):
        if t in self.records or self.counts(t)>=7 or self.phase=='running' and t==self.active:raise ValueError('Team unavailable / 팀 정원 초과 또는 경기 중')
        pid=secrets.token_urlsafe(16)
        used={p['slot'] for p in self.players.values() if p['team']==t}
        slot=next(i for i in range(7) if i not in used)
        self.players[pid]={'name':name[:24],'team':t,'slot':slot,'cpu':cpu,'online':cpu,'x':0,'y':0,'dx':0,'dy':0,'angle':0,'boost':0,'light':0,'shield':0,'overview':0,'blocks':0,'breaking':None,'sprint_until':0,'sprint_ready':0,'threat':False,'push_ready':0,'pushed_until':0,'push_guard':0,'shove_until':0,'knock':None,'call_ready':0,'immune':0,'dead_until':0,'event':None,'pickup':None,'last':0,'deaths':0}
        return pid
    def fill(self,t):
        if self.phase=='running' and t==self.active or t in self.records:raise ValueError('Team unavailable')
        for i in range(7-self.counts(t)):self.new('CPU '+str(self.counts(t)+1),t,True)
    def remove(self,t,slot):
        if self.phase=='running' and t==self.active or t in self.records:raise ValueError('Team locked')
        pid=next((pid for pid,p in self.players.items() if p['team']==t and p['slot']==slot),None)
        if pid is not None:self.players.pop(pid)
    def begin(self,t,countdown=COUNTDOWN_SECONDS,map_index=None):
        if type(t) is not int or not 0<=t<len(TEAMS):raise ValueError('Invalid team')
        if self.phase=='running' or not 1<=self.counts(t)<=7:raise ValueError('At least 1 member required; finish the active match first.')
        if map_index is not None and (type(map_index) is not int or not 0<=map_index<len(MAPS)):raise ValueError('Invalid map')
        if map_index is None:
            candidates=[i for i in range(len(MAPS)) if i not in (self.last_map,self.assignment[t])]
            map_index=random.choice(candidates)
        self.assignment[t]=map_index;self.last_map=map_index
        self.records.pop(t,None);self.round_serial+=1
        self.active=t;self.round_id=secrets.token_hex(8);self.relocations=0;self.raid=None;self.phase='running';self.start=time.monotonic()+countdown;self.world=clone(MAPS[self.assignment[t]]);self.item_queue=[];self.loot_rng=random.Random();self.rng=random.Random(9817+self.assignment[t]);self.mobs=[];self.winner=None;self.next_mob=self.start+5;self.initial_wave=False;self.calls=[];self.broadcast={'mode':'auto','slot':None};self.lights_on=False
        for p in self.players.values():
            if p['team']==t:
                p.pop('way',None)
                p.update(x=self.world['starts'][p['slot']][0],y=self.world['starts'][p['slot']][1],dx=0,dy=0,boost=0,light=0,shield=0,overview=0,blocks=0,breaking=None,sprint_until=0,sprint_ready=0,threat=False,push_ready=0,pushed_until=0,push_guard=0,shove_until=0,knock=None,call_ready=0,immune=self.start+3,dead_until=0,event=None,pickup=None,last=0,deaths=0)
    def finish(self,p=None):
        if self.phase!='running':return
        elapsed=round(max(0,time.monotonic()-self.start),3)
        self.records[self.active]={'seconds':elapsed if p else None,'winner':p['name'] if p else 'DNF','deaths':sum(q['deaths'] for q in self.players.values() if q['team']==self.active)}
        self.raid=None;self.item_queue=[];self.winner=p['name'] if p else 'DNF';self.phase='finished';self.calls=[];self.broadcast={'mode':'results','slot':None};self.lights_on=False
    def lobby(self):
        if self.phase=='running':self.finish()
        self.phase='lobby';self.raid=None;self.item_queue=[];self.active=None;self.world=None;self.mobs=[];self.calls=[];self.broadcast={'mode':'auto','slot':None};self.lights_on=False
    def reset(self):
        self.lobby();self.players.clear();self.records.clear();self.assignment=[None]*len(TEAMS);self.last_map=None;self.winner=None
    def valid(self,x,y,r=.19):
        g=self.world['grid']
        return all(0<=int(xx)<N and 0<=int(yy)<N and not g[int(yy)][int(xx)] for xx in (x-r,x+r) for yy in (y-r,y+r))
    def move(self,p,dx,dy,speed,dt):
        norm=max(1,math.hypot(dx,dy));dx/=norm;dy/=norm
        x=p['x']+dx*speed*dt;y=p['y']+dy*speed*dt
        if self.valid(x,p['y']):p['x']=x
        if self.valid(p['x'],y):p['y']=y
        if abs(dx)+abs(dy)>.05:p['angle']=math.atan2(dy,dx)
    def next_step(self,p,target,field=None):
        s=(int(p['x']),int(p['y']));g=self.world['grid'];d=field if field is not None else distances(g,target)
        # Center in a cell before turning at a corner.
        cx,cy=s[0]+.5,s[1]+.5
        if abs(cx-p['x'])>.10 or abs(cy-p['y'])>.10:
            if p.get('way')!=s:return cx-p['x'],cy-p['y']
        ns=[(s[0]+a,s[1]+b) for a,b in DIR if (s[0]+a,s[1]+b) in d]
        if not ns or s==target:return cx-p['x'],cy-p['y']
        n=min(ns,key=d.get);p['way']=s
        return n[0]+.5-p['x'],n[1]+.5-p['y']
    def event(self,p,kind):
        p['event']={'id':secrets.token_hex(6),'kind':kind,'at':time.monotonic()}
    def trigger_trap(self,p,kind,players):
        if kind not in TRAP_ITEM_TYPES:return
        effect='prank' if kind==4 else 'hands'
        # CPU collectors never send a jumpscare to an actual participant.
        others=[q for q in players if q is not p and q['team']==p['team'] and not q['cpu'] and q['online'] and not q['dead_until']]
        target=self.loot_rng.choice(others) if not p['cpu'] and others and self.loot_rng.random()<.5 else p
        self.event(target,effect)
        if target is not p:self.event(p,'sent')
        return target
    def call(self,pid):
        p=self.players.get(pid);now=time.monotonic()
        if not p or p['cpu'] or self.phase!='running' or p['team']!=self.active or p['dead_until'] or not p['online']:return False
        if now<self.start or now<p['call_ready']:return False
        p['call_ready']=now+CALL_COOLDOWN
        self.calls=[v for v in self.calls if v['until']>now]
        self.calls.append({'id':secrets.token_hex(5),'slot':p['slot'],'team':p['team'],'name':p['name'],'x':p['x'],'y':p['y'],'until':now+CALL_DURATION})
        return True
    def wall_target(self,p):
        x,y=int(p['x']),int(p['y']);a=p['angle'];dx,dy=math.cos(a),math.sin(a)
        if abs(dx)>=abs(dy):x+=1 if dx>=0 else -1
        else:y+=1 if dy>=0 else -1
        if 0<x<N-1 and 0<y<N-1 and self.world['grid'][y][x]==1 and math.hypot(x+.5-p['x'],y+.5-p['y'])<=1.48:return (x,y)
        return None
    def break_wall(self,pid):
        p=self.players.get(pid);now=time.monotonic()
        if not p or self.phase!='running' or now<self.start or p['team']!=self.active or not p['online'] or p['cpu'] or p['dead_until'] or not p['blocks'] or p['breaking'] or p['pushed_until']>now:return False
        target=self.wall_target(p)
        if target is None:return False
        x,y=target;p['angle']=math.atan2(y+.5-p['y'],x+.5-p['x']);p['breaking']={'x':x,'y':y,'until':now+BREAK_DURATION};p['dx']=p['dy']=0
        return True
    def push_options(self,p,now):
        if self.phase!='running' or now<self.start or p['team']!=self.active or p['dead_until'] or p['pushed_until']>now or p['breaking'] or p['cpu'] or not p['online']:return []
        g=self.world['grid'];options=[]
        for q in self.players.values():
            if q is p or q['team']!=p['team'] or q['dead_until'] or q['push_guard']>now or q['immune']>now or not q['online']:continue
            if not line_of_sight(g,p,q,PUSH_RANGE):continue
            for m in self.mobs:
                if m.get('stunned_until',0)<=now and line_of_sight(g,m,p) and line_of_sight(g,m,q) and math.hypot(m['x']-q['x'],m['y']-q['y'])>.52:
                    options.append((math.hypot(p['x']-q['x'],p['y']-q['y']),math.hypot(m['x']-q['x'],m['y']-q['y']),q,m))
        return sorted(options,key=lambda v:(v[0],v[1],v[2]['slot']))
    def push(self,pid,slot):
        p=self.players.get(pid);now=time.monotonic()
        if not p or p['cpu'] or not p['online'] or now<p['push_ready']:return False
        option=next((v for v in self.push_options(p,now) if v[2]['slot']==slot),None)
        if not option:return False
        _,distance,q,m=option;dx=(m['x']-q['x'])/distance;dy=(m['y']-q['y'])/distance
        # Validate the shove path without teleporting the victim.
        length=min(PUSH_DISTANCE,max(0,distance-.28))
        if length<.04 or not self.valid(q['x']+dx*.04,q['y']+dy*.04):return False
        p.update(push_ready=now+PUSH_COOLDOWN,shove_until=now+.36,angle=math.atan2(q['y']-p['y'],q['x']-p['x']))
        q.update(pushed_until=now+PUSH_LOCK,push_guard=now+4,breaking=None,dx=0,dy=0,last=0,sprint_until=0,angle=math.atan2(dy,dx),knock={'dx':dx,'dy':dy,'left':length})
        m.update(forced_slot=q['slot'],forced_until=now+2.5)
        self.event(p,'push_sent');self.event(q,'pushed');return True
    def advance_knock(self,p,dt):
        k=p.get('knock')
        if not k:return
        left=min(k['left'],PUSH_SPEED*dt)
        while left>1e-6:
            step=min(.06,left);x=p['x']+k['dx']*step;y=p['y']+k['dy']*step
            if not self.valid(x,y):p['knock']=None;return
            p['x'],p['y']=x,y;k['left']-=step;left-=step
            m=next((m for m in self.mobs if math.hypot(p['x']-m['x'],p['y']-m['y'])<.52 and m.get('stunned_until',0)<=time.monotonic()),None)
            if m is not None:
                p['knock']=None;self.monster_hit(m,p,time.monotonic());return
        if k['left']<=1e-6:p['knock']=None
    def sprint(self,pid):
        p=self.players.get(pid);now=time.monotonic()
        if not p or self.phase!='running' or now<self.start or p['team']!=self.active or p['cpu'] or not p['online'] or p['dead_until'] or p['breaking'] or p['pushed_until']>now or not p['threat'] or now<p['sprint_ready']:return False
        p['sprint_until']=now+SPRINT_DURATION;p['sprint_ready']=p['sprint_until']+SPRINT_COOLDOWN
        return True
    def respawn_items(self,now,players):
        if not self.item_queue or self.item_queue[0][0]>now:return
        w=self.world;g=w['grid'];occupied={(it['x'],it['y']) for it in w['items']};living=[p for p in players if not p['dead_until']]
        candidates=[(x+.5,y+.5) for y,row in enumerate(g) for x,v in enumerate(row) if not v and (x+.5,y+.5) not in occupied and [x+.5,y+.5]!=w['exit'] and all(math.hypot(x+.5-p['x'],y+.5-p['y'])>=2.5 and not line_of_sight(g,p,{'x':x+.5,'y':y+.5},PLAYER_VISION_BOOST if p['light']>now else PLAYER_VISION) for p in living)]
        remaining=[]
        for due,ox,oy in self.item_queue:
            if due>now or len(w['items'])>=ITEM_LIMIT:
                remaining.append((due,ox,oy));continue
            pool=[q for q in candidates if math.hypot(q[0]-ox,q[1]-oy)>=2]
            if not pool:remaining.append((now+1,ox,oy));continue
            x,y=self.loot_rng.choice(pool);candidates.remove((x,y));w['items'].append({'x':x,'y':y,'kind':roll_item_kind(self.loot_rng)})
        self.item_queue=sorted(remaining)
    def step(self,dt):
        if self.phase!='running':return
        now=time.monotonic()
        if now<self.start:return
        ps=[p for p in self.players.values() if p['team']==self.active]
        ex=self.world['exit']
        self.step_raid(now,ps)
        self.respawn_items(now,ps)
        for p in ps:
            if p['dead_until']:
                if now<p['dead_until']:continue
                p['x'],p['y']=self.world['starts'][p['slot']];p.update(dead_until=0,immune=now+3,dx=0,dy=0,last=0);self.event(p,'respawn')
            if p['breaking']:
                b=p['breaking'];x,y=b['x'],b['y']
                if self.world['grid'][y][x]==0:p['breaking']=None
                elif now>=b['until']:
                    self.world['grid'][y][x]=0;p['blocks']-=1;p['breaking']=None;self.event(p,'broken')
                else:continue
            dx,dy=p['dx'],p['dy']
            if p['cpu']:
                dx,dy=self.next_step(p,(int(ex[0]),int(ex[1])));mag=math.hypot(dx,dy);step=min(1,mag/max(.001,1.8*dt*(1.45 if p['boost']>now else 1)));dx,dy=(dx/mag*step,dy/mag*step) if mag>.025 else (0,0)
            elif now-p['last']>.35:dx=dy=0
            if now<p['pushed_until']:dx=dy=0
            if now<p.get('shove_until',0):dx=dy=0
            self.advance_knock(p,dt)
            if p['dead_until']:continue
            self.move(p,dx,dy,max((1.8 if p['cpu'] else 3.0)*(1.45 if p['boost']>now else 1),SPRINT_SPEED if p['sprint_until']>now else 0),dt)
            for it in self.world['items'][:]:
                if math.hypot(p['x']-it['x'],p['y']-it['y'])<.42:
                    if it['kind'] in TRAP_ITEM_TYPES and now<self.start+TRAP_START_GRACE:continue
                    self.world['items'].remove(it);self.item_queue.append((now+ITEM_RESPAWN_SECONDS,it['x'],it['y']));self.item_queue.sort();k=it['kind'];p['pickup']={'id':secrets.token_hex(6),'at':now}
                    if k==0:p['light']=now+LIGHT_DURATION;self.event(p,'light')
                    elif k==1:p['boost']=now+10;self.event(p,'speed')
                    elif k==2:p['shield']=now+20;self.event(p,'armor')
                    elif k in TRAP_ITEM_TYPES:self.trigger_trap(p,k,ps)
                    elif k==6:p['overview']=now+5;self.event(p,'overview')
                    elif k==7:p['blocks']+=1;self.event(p,'breaker')
            if math.hypot(p['x']-ex[0],p['y']-ex[1])<.43:self.finish(p);return
        living=[p for p in ps if not p['dead_until']]
        fields={p['slot']:distances(self.world['grid'],(int(p['x']),int(p['y']))) for p in living} if living and (self.mobs or now>=self.next_mob) else {}
        if now>=self.next_mob and len(self.mobs)<MAX_ENEMIES and living:
            g=self.world['grid'];wave=INITIAL_ENEMIES if not self.initial_wave else 1
            self.initial_wave=True
            cells=[(x,y) for y,row in enumerate(g) for x,v in enumerate(row) if not v and all(math.hypot(x+.5-p['x'],y+.5-p['y'])>=3 for p in living) and math.hypot(x+.5-ex[0],y+.5-ex[1])>=2]
            for j in range(min(wave,MAX_ENEMIES-len(self.mobs))):
                target=living[j%len(living)];field=fields[target['slot']]
                available=[(x,y) for x,y in cells if all(math.hypot(x+.5-m['x'],y+.5-m['y'])>=2.5 for m in self.mobs)]
                if not available:break
                preferred=[q for q in available if 8<=field.get(q,999)<=18]
                pool=preferred or sorted(available,key=lambda q:abs(field.get(q,999)-13))[:12]
                x,y=self.rng.choice(pool)
                self.mobs.append({'id':len(self.mobs),'kind':ENEMY_TYPES[self.assignment[self.active]],'x':x+.5,'y':y+.5,'angle':0,'chase':0,'speed':1.55,'trail':[],'target_slot':None,'last_seen':None,'last_seen_at':0,'patrol':None,'last_mark':now})
            self.next_mob=now+20
        assigned={};g=self.world['grid']
        for p in ps:p['threat']=False
        for m in self.mobs:
            if not living or m.get('stunned_until',0)>now:continue
            cell=(int(m['x']),int(m['y']))
            visible=[p for p in living if not p['dead_until'] and line_of_sight(g,m,p)]
            for p in visible:p['threat']=True
            if visible:
                p=min(visible,key=lambda p:fields[p['slot']].get(cell,999)+assigned.get(p['slot'],0)*4-(3 if m.get('target_slot')==p['slot'] else 0)-(1000 if m.get('forced_until',0)>now and m.get('forced_slot')==p['slot'] else 0))
                assigned[p['slot']]=assigned.get(p['slot'],0)+1
                if m.get('target_slot')!=p['slot']:m['chase']=0
                m.update(target_slot=p['slot'],last_seen=(p['x'],p['y']),last_seen_at=now,patrol=None)
                m['chase']=min(20,m.get('chase',0)+dt);m['speed']=chase_speed(m['chase'])
                goal=(p['x'],p['y']);field=fields[p['slot']]
            elif m.get('last_seen') and now-m.get('last_seen_at',0)<LOST_TIMEOUT:
                # Search only the last observed location, never the hidden live coordinates.
                goal=m['last_seen'];field=None;m['speed']=min(2.8,chase_speed(m.get('chase',0)))
                for p in living:
                    if p['slot']==m.get('target_slot'):p['threat']=True
            else:
                if m.get('last_seen'):m.pop('way',None)
                m.update(target_slot=None,last_seen=None,last_seen_at=0,chase=0,speed=1.55)
                goal=m.get('patrol')
                if not goal or math.hypot(m['x']-goal[0],m['y']-goal[1])<.25:
                    d=distances(g,cell);pool=[(x+.5,y+.5) for (x,y),v in d.items() if 4<=v<=10]
                    goal=self.rng.choice(pool) if pool else (m['x'],m['y']);m['patrol']=goal
                field=None
            target=(int(goal[0]),int(goal[1]))
            if cell==target:dx,dy=goal[0]-m['x'],goal[1]-m['y']
            else:dx,dy=self.next_step(m,target,field)
            mag=math.hypot(dx,dy)
            if mag>.025:
                step=min(1,mag/max(.001,m['speed']*dt));self.move(m,dx/mag*step,dy/mag*step,m['speed'],dt)
            if now-m.get('last_mark',0)>.27:
                marks=m.setdefault('trail',[]);marks.append([round(m['x'],2),round(m['y'],2)]);del marks[:-20];m['last_mark']=now
            for p in ps:
                if not p['dead_until'] and math.hypot(p['x']-m['x'],p['y']-m['y'])<.52 and now>p['immune']:
                    self.monster_hit(m,p,now)
                    if m.get('stunned_until',0)>now:break
    def monster_hit(self,m,p,now):
        if p['dead_until'] or p['immune']>now or m.get('stunned_until',0)>now:return
        pushed=p['pushed_until']>now
        if pushed:
            m.update(stunned_until=now+PUSH_STUN,forced_slot=None,forced_until=0,chase=0,speed=0);p['knock']=None
        if p['shield']>now:p['shield']=0;p['immune']=now+3;self.event(p,'shield')
        else:
            p.update(dead_until=now+3,dx=0,dy=0,boost=0,light=0,shield=0,overview=0,breaking=None,sprint_until=0,pushed_until=0,shove_until=0,threat=False,knock=None);p['deaths']+=1;p.pop('way',None);self.event(p,'caught_'+m.get('kind',ENEMY_TYPES[self.assignment[self.active]]))
        m['chase']=0;m['speed']=0 if pushed else chase_speed(0)

    def launch_raid(self,round_id,direction,lane):
        now=time.monotonic()
        if self.phase!='running' or now<self.start or round_id!=self.round_id:raise ValueError('경기 중에만 공격할 수 있습니다.')
        if direction not in ('right','left','down','up') or not isinstance(lane,int) or not 1<=lane<N-1:raise ValueError('공격 방향과 줄을 선택하세요.')
        if self.raid:raise ValueError('기존 공격이 진행 중입니다.')
        self.raid={'id':secrets.token_hex(6),'direction':direction,'lane':lane+.5,'start':now+RAID_WARNING,'last':-1.5,'hit':set()}
    def raid_position(self,now):
        return min(N+1.5,max(-1.5,(now-self.raid['start'])*RAID_SPEED-1.5))
    def raid_snapshot(self,now):
        if not self.raid:return None
        a=self.raid
        return {'id':a['id'],'direction':a['direction'],'lane':a['lane'],'warning':max(0,a['start']-now),'progress':self.raid_position(now),'speed':RAID_SPEED,'half_width':RAID_HALF_WIDTH}
    def step_raid(self,now,ps):
        a=self.raid
        if not a or now<a['start']:return
        pos=self.raid_position(now);prev=a['last'];horizontal=a['direction'] in ('right','left');reverse=a['direction'] in ('left','up')
        for p in ps:
            if p['dead_until'] or p['immune']>now or p['slot'] in a['hit']:continue
            along=p['x'] if horizontal else p['y'];cross=p['y'] if horizontal else p['x']
            if reverse:along=N-along
            if abs(cross-a['lane'])<=RAID_HALF_WIDTH and prev-0.9<=along<=pos+0.9:
                a['hit'].add(p['slot'])
                if p['shield']>now:
                    p['shield']=0;p['immune']=now+3;self.event(p,'shield')
                else:
                    p.update(dead_until=now+3,dx=0,dy=0,boost=0,light=0,shield=0,overview=0,breaking=None,sprint_until=0,pushed_until=0,threat=False);p['deaths']+=1;p['knock']=None;p.pop('way',None);self.event(p,'caught_oni')
        a['last']=pos
        if pos>=N+1.5:self.raid=None
    def relocate(self,round_id,kind,ident,x,y):
        if self.phase!='running' or time.monotonic()<self.start or round_id!=self.round_id:raise ValueError('이동 가능한 경기 상태가 아닙니다.')
        if kind not in ('player','monster') or not math.isfinite(x) or not math.isfinite(y):raise ValueError('Invalid relocation')
        if not (0<=x<N and 0<=y<N):raise ValueError('미로 밖으로 이동할 수 없습니다.')
        x,y=math.floor(x)+.5,math.floor(y)+.5
        if not self.valid(x,y):raise ValueError('벽이 아닌 통로를 선택하세요.')
        if kind=='player':
            p=next((q for q in self.players.values() if q['team']==self.active and q['slot']==ident),None)
            if not p or p['dead_until']:raise ValueError('부활한 참가자만 이동 가능합니다.')
            p.update(x=x,y=y,dx=0,dy=0,last=0,breaking=None,pushed_until=0,knock=None,shove_until=0,threat=False)
            p.pop('way',None)
            self.event(p,'relocated')
        else:
            m=next((q for q in self.mobs if q['id']==ident),None)
            if m is None:raise ValueError('괴물이 존재하지 않습니다.')
            m.update(x=x,y=y,chase=0,speed=1.55,stunned_until=0,target_slot=None,last_seen=None,last_seen_at=0,patrol=None,forced_slot=None,forced_until=0,trail=[],last_mark=time.monotonic())
            m.pop('way',None)
        self.relocations+=1
        return x,y
    def set_lights(self,on):
        if self.phase!='running':raise ValueError('No active match')
        if not isinstance(on,bool):raise ValueError('Invalid lighting setting')
        self.lights_on=on
    def set_broadcast(self,mode,slot=None):
        if mode not in ('auto','overview','follow','lobby','results'):raise ValueError('Invalid broadcast mode')
        if mode in ('overview','follow') and self.phase!='running':raise ValueError('No active match')
        if mode=='follow':
            if not any(p['team']==self.active and p['slot']==slot for p in self.players.values()):raise ValueError('Invalid observer target')
        else:slot=None
        self.broadcast={'mode':mode,'slot':slot}
    def leaderboard(self):
        ordered=sorted(self.records.items(),key=lambda it:(it[1]['seconds'] is None,it[1]['seconds'] if it[1]['seconds'] is not None else float('inf'),it[0]))
        result=[];previous=None;rank=None
        for i,(t,r) in enumerate(ordered):
            seconds=r['seconds']
            if seconds is None:rank=None
            elif previous!=seconds:rank=i+1
            result.append({'team':t,'rank':rank,'seconds':seconds,'winner':r['winner'],'deaths':r.get('deaths',0),'status':'DNF' if seconds is None else 'CLEAR'})
            previous=seconds
        return result
    def snapshot(self,role,pid=None):
        now=time.monotonic();p=self.players.get(pid);spectator=role in ('admin','screen')
        out={'phase':self.phase,'round_serial':self.round_serial,'active':self.active,'records':self.records,'leaderboard':self.leaderboard(),'winner':self.winner,'countdown':max(0,round(self.start-now,3)) if self.phase=='running' else 0,'elapsed':round(max(0,now-self.start),2) if self.phase=='running' else (self.records.get(self.active,{}).get('seconds') or 0),'teams':[{'name':t,'color':COLORS[i],'count':self.counts(i),'online':sum(p['team']==i and p['online'] and not p['cpu'] for p in self.players.values()),'cpu_count':sum(p['team']==i and p['cpu'] for p in self.players.values()),'map':self.assignment[i] if spectator else None,'members':[{'name':q['name'],'cpu':q['cpu'],'online':q['online'],'slot':q['slot']} for q in self.players.values() if q['team']==i] if role=='admin' else []} for i,t in enumerate(TEAMS)]}
        if self.phase=='running' and (spectator or p and p['team']==self.active):out['raid']=self.raid_snapshot(now)
        if spectator:
            out['broadcast']=self.broadcast;out['lights_on']=self.lights_on
            if role=='admin':out.update(round_id=self.round_id,relocations=self.relocations)
            if self.world:
                remaining=distances(self.world['grid'],tuple(map(int,self.world['exit'])))
                out.update(world=self.world,mobs=[dict(m,stun=max(0,m.get('stunned_until',0)-now)) for m in self.mobs],players=[dict({k:q[k] for k in ('name','slot','x','y','angle','cpu','online','deaths','dead_until','threat')},shove=max(0,q.get('shove_until',0)-now),pushed=max(0,q['pushed_until']-now),light=max(0,q['light']-now),sprint=max(0,q['sprint_until']-now),dead=max(0,q['dead_until']-now),moving=math.hypot(q['dx'],q['dy'])>.05 or q['cpu'],distance=remaining.get((int(q['x']),int(q['y'])),999),shield=max(0,q['shield']-now),boost=max(0,q['boost']-now),overview=max(0,q['overview']-now),lights_on=self.lights_on,blocks=q['blocks'],breaking=({'x':q['breaking']['x'],'y':q['breaking']['y'],'remaining':max(0,q['breaking']['until']-now)} if q['breaking'] else None),event=(dict(q['event'],age=max(0,now-q['event'].get('at',now))) if q['event'] else None),calls=[{'id':v['id'],'name':v['name'],'x':v['x'],'y':v['y'],'remaining':round(v['until']-now,2)} for v in self.calls if v['team']==q['team'] and v['slot']!=q['slot'] and v['until']>now],nearby_slots=[v['slot'] for v in self.players.values() if v is not q and v['team']==q['team'] and not v['dead_until'] and v['online'] and line_of_sight(self.world['grid'],q,v,PLAYER_VISION_BOOST if q['light']>now else PLAYER_VISION)]) for q in self.players.values() if q['team']==self.active])
        if p:
            out['me']={'lights_on':self.phase=='running' and p['team']==self.active and self.lights_on,'name':p['name'],'team':p['team'],'x':p['x'],'y':p['y'],'angle':p['angle'],'boost':max(0,p['boost']-now),'light':max(0,p['light']-now),'shield':max(0,p['shield']-now),'overview':max(0,p['overview']-now),'blocks':p['blocks'],'breaking':({'x':p['breaking']['x'],'y':p['breaking']['y'],'remaining':max(0,p['breaking']['until']-now)} if p['breaking'] else None),'sprint':max(0,p['sprint_until']-now),'sprint_cd':max(0,p['sprint_ready']-now),'threat':p['threat'],'push_cd':max(0,p['push_ready']-now),'shove':max(0,p.get('shove_until',0)-now),'pushed':max(0,p['pushed_until']-now),'call_cd':max(0,p['call_ready']-now),'deaths':p['deaths'],'dead':max(0,p['dead_until']-now),'immune':max(0,p['immune']-now),'event':(dict(p['event'],age=max(0,now-p['event'].get('at',now))) if p['event'] else None),'pickup':(dict(id=p['pickup']['id'],age=max(0,now-p['pickup']['at'])) if p.get('pickup') else None)}
            if self.phase=='running' and p['team']==self.active and not p['dead_until']:
                out['calls']=[{'id':v['id'],'name':v['name'],'x':v['x'],'y':v['y'],'remaining':round(v['until']-now,2)} for v in self.calls if v['team']==p['team'] and v['slot']!=p['slot'] and v['until']>now]
            if self.world and p['team']==self.active:
                # Only nearby, directly visible teammates are revealed; no global tracking.
                if self.phase=='running' and not p['dead_until']:
                    out['nearby']=[dict({k:q[k] for k in ('name','slot','x','y','angle','cpu')},moving=math.hypot(q['dx'],q['dy'])>.05 or q['cpu'],shove=max(0,q.get('shove_until',0)-now),pushed=max(0,q['pushed_until']-now)) for q in self.players.values() if q is not p and q['team']==p['team'] and not q['dead_until'] and q['online'] and line_of_sight(self.world['grid'],p,q,PLAYER_VISION_BOOST if p['light']>now else PLAYER_VISION)]
                    out['push_targets']=[{'slot':q['slot'],'name':q['name']} for _,_,q,m in self.push_options(p,now)][:1] if p['push_ready']<=now else []
                out.update(world={'grid':self.world['grid'],'exit':self.world['exit'],'theme':self.world['theme'],'items':[{'x':v['x'],'y':v['y']} for v in self.world['items'] if self.lights_on or line_of_sight(self.world['grid'],p,v,PLAYER_VISION_BOOST if p['light']>now else PLAYER_VISION)]},mobs=[dict({k:v for k,v in m.items() if k in ('id','kind','x','y','angle','speed','trail','chase')},stun=max(0,m.get('stunned_until',0)-now)) for m in self.mobs if self.lights_on or (self.phase=='running' and not p['dead_until'] and p['overview']>now) or math.hypot(m['x']-p['x'],m['y']-p['y'])<11])
        return out

HTML=r"""<!doctype html><html lang="ko"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1,maximum-scale=1,user-scalable=no"><title>THE DARK MAZE</title><style>
*{box-sizing:border-box}html,body{margin:0;width:100%;height:100%;background:#080a0b;color:#ddd;font:14px system-ui,sans-serif;overflow:hidden}button,input,select{font:inherit;color:inherit;border:1px solid #3d4948;background:#111818;padding:12px;border-radius:4px}button{cursor:pointer;letter-spacing:.06em}button:hover{border-color:#df7761;color:#fff}button.primary{background:#81352e;border-color:#bd5c4b}button:disabled{opacity:.35;cursor:default}h1,h2,p{margin:0}h1{font:900 clamp(42px,9vw,122px)/.88 Georgia,serif;letter-spacing:.035em;color:#d1d1c4;text-shadow:0 4px 0 #272e2c,0 0 35px #8b332c;text-align:center}small,.muted{color:#82918e;letter-spacing:.1em}.eyebrow{color:#b86d5d;letter-spacing:.45em;font-size:11px}.top{position:absolute;left:0;right:0;top:0;display:flex;align-items:center;justify-content:space-between;padding:12px 18px;background:linear-gradient(#060809ee,transparent);z-index:5;pointer-events:none}.top>*{pointer-events:auto}.top strong{letter-spacing:.15em;font-family:Georgia}.clock{font:700 26px ui-monospace,monospace;color:#eadbc0}#view{position:absolute;width:100%;height:100%;inset:0}#menu{position:absolute;inset:0;overflow:auto;display:flex;align-items:center;justify-content:center;flex-direction:column;padding:48px 18px 22px;gap:20px;background:radial-gradient(ellipse at 50% 40%,#11191422,#030506b5 75%)}.panel{width:min(450px,94vw);background:#080c0de8;border:1px solid #38413c;padding:22px;display:grid;gap:12px;box-shadow:0 16px 50px #000b}.panel h2{font:24px Georgia}.line{display:flex;gap:8px;align-items:center;flex-wrap:wrap}.line>*{flex:1}.teams{display:grid;grid-template-columns:repeat(2,1fr);gap:6px}.team{border-left:3px solid var(--c);text-align:left;padding:10px;display:flex;justify-content:space-between;gap:8px}.selected{outline:1px solid #fff;background:#29312f}.full{width:100%}.hidden{display:none!important}#operator{position:absolute;inset:60px 0 0 auto;width:min(350px,95vw);overflow:auto;padding:12px;background:#080c0de8;border-left:1px solid #35433e;z-index:6}#operator .team{display:block;margin-bottom:6px}#operator .team small{display:block;letter-spacing:0;margin-top:5px}#rank{width:min(360px,90vw);background:#080c0ddd;border:1px solid #35413e;padding:12px;display:grid;gap:6px}#rank div{display:flex;justify-content:space-between;border-bottom:1px solid #26302d;padding:6px}#qr{width:145px;height:145px;background:#fff;padding:5px}#status{color:#de8d75;min-height:18px}#hud{position:absolute;left:16px;top:68px;display:grid;gap:8px;z-index:4;pointer-events:none}#hud span{background:#090d0cbd;border-left:2px solid #918a69;padding:6px 10px}#stick{position:absolute;bottom:max(28px,env(safe-area-inset-bottom));left:24px;width:132px;height:132px;border:1px solid #c6d7ca66;border-radius:50%;background:radial-gradient(#dbe4d318,#10141277);touch-action:none;z-index:6;display:grid;place-items:center}#stick:after{content:'';position:absolute;inset:14px;border:1px dashed #bbc5bb3b;border-radius:50%;pointer-events:none}#knob{width:53px;height:53px;border:1px solid #b7c0a7;background:#6d776c77;border-radius:50%;pointer-events:none}#scare{position:absolute;inset:0;z-index:8;pointer-events:none;display:grid;place-items:center;background:#160908c9}#scare svg{width:min(85vw,650px);height:85vh;filter:drop-shadow(0 0 35px #a02c20);animation:lunge .65s ease-out both}@keyframes lunge{0%{transform:scale(.35);opacity:.2}28%{transform:scale(1.15);opacity:1}100%{transform:scale(1);opacity:0}}#notice{position:absolute;bottom:22px;right:18px;color:#b8b3a1;z-index:5;max-width:45%;text-align:right}.screenRank{position:absolute;right:15px;top:80px;z-index:4}.screenTitle{display:flex;gap:20px;align-items:center;flex-wrap:wrap;justify-content:center}.screenTitle #rank{width:320px}@media(max-height:700px){#menu{justify-content:flex-start;gap:12px}h1{font-size:clamp(35px,8vh,80px)}.panel{padding:14px;gap:8px}}@media(pointer:fine){#stick{opacity:.5}}

#reward{position:absolute;z-index:7;top:19%;left:50%;transform:translateX(-50%);background:linear-gradient(135deg,#14251ce8,#080f0dd9);border:1px solid #a7dcb582;border-left:4px solid #c1f4ba;box-shadow:0 0 24px #a0f5a533;padding:14px 22px;text-align:center;pointer-events:none;min-width:210px}#reward b{display:block;letter-spacing:.12em;font-size:15px;color:#e1f9d0}#reward small{display:block;letter-spacing:0;color:#a9c3ad;margin-top:6px}#scare.faceMode{background:radial-gradient(ellipse,#101815e0,#000f)}#scare.faceMode svg{width:min(96vw,740px);height:98vh;filter:drop-shadow(0 0 36px #000);animation:faceAttack 1.1s ease-in-out both}@keyframes faceAttack{0%{transform:scale(.48) translateY(10%);opacity:0}11%{transform:scale(1.19) rotate(-3deg);opacity:1}24%{transform:scale(1.12) rotate(2deg)}60%{transform:scale(1.19) rotate(-1deg);opacity:1}100%{transform:scale(1.45);opacity:0}}#scare.handsMode{background:#010303a0;animation:handShade 2.3s both;overflow:hidden}
#scare .hand{position:absolute;top:0;width:74vw;height:100%;display:flex;align-items:center;justify-content:center;filter:drop-shadow(0 0 22px #000f);will-change:transform}
#scare .hand svg{flex:none;width:92vh;height:75vw;max-width:none;filter:none;animation:none;overflow:visible;transform:rotate(90deg) scale(1.15)}
#scare .leftHand{left:-13vw;animation:leftGrab 2.3s cubic-bezier(.22,.8,.35,1) both}
#scare .rightHand{right:-13vw;animation:rightGrab 2.3s cubic-bezier(.22,.8,.35,1) both}
#scare .rightHand svg{transform:rotate(-90deg) scaleX(-1) scale(1.15)}
@keyframes leftGrab{0%{transform:translateX(-110%)}12%,80%{transform:translateX(11%)}100%{transform:translateX(-110%)}}
@keyframes rightGrab{0%{transform:translateX(110%)}12%,80%{transform:translateX(-11%)}100%{transform:translateX(110%)}}
@keyframes handShade{0%,100%{opacity:0}12%,80%{opacity:1}}
@media(orientation:portrait){#scare .hand{width:83vw;top:0;height:100%}#scare .hand svg{width:100vw;height:115vw;transform:rotate(90deg) scale(1.25)}#scare .rightHand svg{transform:rotate(-90deg) scaleX(-1) scale(1.25)}#scare .leftHand{left:-24vw}#scare .rightHand{right:-24vw}}
#scare.deathMode{background:radial-gradient(ellipse,#501010e8,#020101);animation:none}#scare .deathGhost{position:absolute;inset:0;display:grid;place-items:center;opacity:.64;animation:deathFade 3s both}#scare .deathGhost svg{animation:none;width:min(94vw,660px);height:91vh;filter:contrast(1.2) saturate(.5)}#scare .deathText{position:absolute;left:0;right:0;bottom:24%;text-align:center;text-shadow:0 0 20px #000,0 3px 8px #000;color:#c7413c}#scare .deathText b{display:block;font-size:clamp(46px,12vw,110px);letter-spacing:.12em;font-family:Georgia,serif}#scare .deathText small{display:block;color:#e6c7ba;font-size:15px;margin-top:12px}@keyframes deathFade{0%{transform:scale(.75);opacity:1}22%{transform:scale(1.12);opacity:.85}100%{transform:scale(1.03);opacity:.13}}
#operator .member{display:inline-flex;align-items:center;gap:2px;margin:2px;padding:3px 4px;background:#1b2422;border-radius:3px}#operator .member button{padding:0 4px;line-height:1.2;font-size:12px;color:#d28e85}#operator .line button{padding:8px 7px;font-size:11px}#operator .line{flex-wrap:wrap}#hud{max-width:calc(100vw - 32px)}#hud span{font-size:12px}#stick{touch-action:none}#view{touch-action:none}
#callBtn{position:absolute;right:24px;bottom:max(32px,env(safe-area-inset-bottom));z-index:6;width:102px;height:102px;border-radius:50%;border:2px solid #91c4ce;background:#142d34e8;color:#d5f6ff;display:flex;flex-direction:column;align-items:center;justify-content:center;gap:3px;touch-action:manipulation;box-shadow:0 0 20px #75cfdf26;padding:4px;letter-spacing:0}#callBtn b{font-size:12px;white-space:nowrap}#callBtn small{font-size:11px;color:#afe7ed;letter-spacing:.05em}#callBtn .callIcon{font-size:22px;line-height:1}#callBtn:disabled{opacity:.55;border-color:#617b83;box-shadow:none}#callBtn.hidden{display:none}@media(max-width:360px){#callBtn{width:86px;height:86px;right:14px;bottom:28px}#callBtn b{font-size:11px}}
#breakBtn{position:absolute;right:37px;bottom:max(145px,calc(env(safe-area-inset-bottom) + 120px));z-index:6;width:78px;height:78px;border-radius:50%;border:2px solid #eac886;background:#3b2a18ed;color:#fff1c7;display:grid;place-content:center;text-align:center;gap:2px;padding:4px;touch-action:manipulation;letter-spacing:0}#breakBtn b{font-size:11px}#breakBtn small{font-size:10px;color:#f0d2a1}#breakBtn .tool{font-size:24px;line-height:1}#breakBtn:disabled{opacity:.52}#breakBtn.hidden{display:none}
#victory{position:absolute;inset:0;z-index:10;pointer-events:none;overflow:hidden;display:grid;place-content:center;text-align:center;background:radial-gradient(ellipse at 50% 40%,#fff9d9 0%,#ead49ed9 17%,#8f7845b0 40%,#151912eb 80%);color:#fffef0;animation:victoryFade 4.5s both}#victory.hidden{display:none}#victory .gate{position:relative;width:clamp(100px,30vw,210px);height:clamp(145px,40vw,290px);margin:0 auto 22px;border:8px solid #f6e1a5;border-radius:48% 48% 0 0;background:linear-gradient(#fff,#fffef0,#fff0b8);box-shadow:0 0 75px 28px #fff6bb,0 0 130px 55px #f8e4a577;animation:gateRise .8s ease-out both}#victory .gate:after{content:"";position:absolute;inset:10px;border:1px solid #fff;border-radius:inherit}#victory h2{font:900 clamp(34px,8vw,90px)/1.03 Georgia,serif;color:#fff8e3;text-shadow:0 3px 0 #795d30,0 0 22px #e4c881;letter-spacing:.06em}#victory p{font-size:clamp(14px,3vw,23px);font-weight:700;color:#fff9df;margin:12px 20px;text-shadow:0 2px 6px #493d22}#victory small{color:#fff6c9;font-size:13px;letter-spacing:.12em}#victory .spark{position:absolute;left:var(--x);top:var(--y);width:5px;height:5px;background:#fff5c7;box-shadow:0 0 12px #fff;animation:victorySpark 2s var(--delay) infinite both}@keyframes victorySpark{0%{transform:translateY(25px) scale(.2);opacity:0}30%{opacity:1}100%{transform:translateY(-70px) scale(1.5);opacity:0}}@keyframes gateRise{from{transform:scale(.65);opacity:0}to{transform:scale(1);opacity:1}}@keyframes victoryFade{0%{opacity:0}9%,82%{opacity:1}100%{opacity:0}}
#victory.trainingVictory{pointer-events:auto;background:radial-gradient(ellipse at 50% 34%,#fffdf0 0%,#cbb278 24%,#665531 48%,#111812 85%);animation:trainingVictoryIn .55s ease-out both}#victoryContinue{position:relative;z-index:1;margin:28px auto 0;padding:15px 22px;color:#fff3cc;background:#352e1e;border:1px solid #e9cf89;box-shadow:0 0 15px #e8cf8055;font-weight:bold}#victory .spark{pointer-events:none}@keyframes trainingVictoryIn{from{opacity:0}to{opacity:1}}
#sprintBtn{position:absolute;right:144px;bottom:max(38px,env(safe-area-inset-bottom));z-index:6;width:80px;height:80px;border:2px solid #f38b60;border-radius:50%;background:#492419ed;color:#ffe2cd;display:grid;place-content:center;gap:2px;text-align:center;padding:4px;touch-action:manipulation;letter-spacing:0;box-shadow:0 0 18px #ee6e4b55}#sprintBtn b{font-size:11px}#sprintBtn .bolt{font-size:24px;line-height:1}#sprintBtn small{font-size:11px;color:#ffd0ab}#sprintBtn:disabled{opacity:.65;box-shadow:none}#sprintBtn.hidden{display:none}#sprintBtn.running{border-color:#fff0a1;background:#654e22ee}@media(max-width:360px){#sprintBtn{right:112px;width:67px;height:67px;bottom:36px}}
/* Dedicated event broadcast layout */
#menu.broadcastMenu{padding:66px 3vw 24px;gap:22px;justify-content:center;background:radial-gradient(ellipse at 50% 0%,#18262399,#060a0be8 72%)}
.broadcastHead{text-align:center}.broadcastHead small{color:#bfa66d;letter-spacing:.3em}.broadcastHead h2{font:900 clamp(36px,6.3vw,92px)/1.05 Georgia,serif;color:#e5e5d4;letter-spacing:.045em;text-shadow:0 3px 25px #a95b3c44}.broadcastHead p{color:#bac7bc;font-weight:700;letter-spacing:.15em;margin-top:8px}
.registrationLayout{display:grid;grid-template-columns:minmax(190px,260px) minmax(400px,900px);gap:22px;width:min(1150px,94vw);align-items:stretch}.qrPanel{display:grid;justify-items:center;align-content:center;gap:10px;border:1px solid #546257;background:#0c1615;padding:22px}.qrPanel #qr{width:min(190px,100%);height:auto;aspect-ratio:1}.qrPanel b{font-size:19px;color:#f0e6c9}.registrationTotal strong{font-size:48px;color:#f4e7bf;font-variant-numeric:tabular-nums}.registrationTotal span{font-size:20px;color:#a2b0a5}.registrationTeams{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:9px}.registrationTeam{background:#0d1717;border:1px solid #30433d;border-left:4px solid var(--team);padding:12px 15px;display:grid;gap:7px}.registrationTeam>div:first-child{display:flex;justify-content:space-between;align-items:center}.registrationTeam b{color:var(--team);font-size:17px;letter-spacing:.06em}.registrationTeam strong{color:#f2efde;font-size:18px}.seatRow{display:grid;grid-template-columns:repeat(7,1fr);gap:5px}.seatRow i{height:9px;background:#23312c;border-radius:1px}.seatRow i.occupied{background:var(--team);box-shadow:0 0 6px var(--team)}.registrationTeam small{font-size:10px;letter-spacing:.07em}.registrationFooter{color:#aab8a9;letter-spacing:.15em}
.broadcastRanking{width:min(1100px,94vw);border:1px solid #3b4d44;background:#0a1213e8;display:grid;gap:0}.rankHead,.rankLine{display:grid;grid-template-columns:80px 1fr 1fr 1.3fr;align-items:center;gap:12px;padding:10px 18px;border-bottom:1px solid #293833}.rankHead{color:#97a89d;font-size:11px;letter-spacing:.13em}.rankLine{font-size:clamp(14px,1.8vw,23px);font-variant-numeric:tabular-nums}.rankLine span{overflow:hidden;text-overflow:ellipsis;white-space:nowrap;color:#b4c0b6}.rankNo{color:#dfd5ba}.rankLine.first{background:#b8a05a1c;border-left:4px solid #efcd76}.rankLine.first .rankNo{color:#f6d37b}.rankLine strong{color:#e6eadf}.lastResult{display:flex;justify-content:center;gap:20px;align-items:center;color:var(--team);font-size:22px}.lastResult span{color:#e5e4d4;font-size:16px}
#liveRank.screenRank{top:58px;right:12px;bottom:14px;width:min(336px,26vw);overflow:auto}.liveBoard{background:#091210ef;border:1px solid #405349;padding:14px;display:grid;gap:10px}.liveBoard h2{font-size:28px}.liveTag{font-size:12px;color:#f18e79;letter-spacing:.15em;display:flex;align-items:center;gap:8px}.liveTag i{width:9px;height:9px;background:#f06b53;border-radius:50%;box-shadow:0 0 10px #f06b53}.liveMapName,.observerName{font-size:12px;color:#c4d1c4}.observerName{border:1px solid #526b5a;padding:8px;color:#f1db9f}.liveRoster{display:grid;gap:4px}.liveRoster>div{display:flex;align-items:center;gap:8px;padding:7px;border:1px solid #273c32;background:#14211c}.liveRoster>div.focused{border-color:#ebcf8f;background:#403b2322}.liveRoster>div>span{flex:1;min-width:0;display:grid;gap:2px}.liveRoster>div>span b{overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.liveRoster>div>span small{font-size:9px;letter-spacing:.08em}.liveRoster>div>strong{font-size:11px;color:#d3c4b6}.slotDot{display:grid;place-items:center;width:23px;height:23px;border:1px solid var(--team);color:var(--team)}.liveBoard .broadcastRanking{width:100%}.liveBoard .rankHead,.liveBoard .rankLine{grid-template-columns:25px 1fr 1fr;gap:4px;padding:7px;font-size:11px}.liveBoard .rankHead span:last-child,.liveBoard .rankLine span:last-child{display:none}.director{display:grid;gap:8px;background:#14201b;border:1px solid #526b5b;padding:10px;margin-bottom:12px}.directorSlots{display:grid;grid-template-columns:1fr 1fr;gap:5px}.directorSlots button{font-size:11px;text-align:left;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;padding:8px}
@media(max-width:850px){#menu.broadcastMenu{justify-content:flex-start}.registrationLayout{grid-template-columns:1fr}.qrPanel{padding:12px;grid-template-columns:auto 1fr;justify-content:center}.qrPanel #qr{grid-row:span 4;width:90px}.registrationTotal strong{font-size:30px}.registrationTeams{grid-template-columns:repeat(2,minmax(0,1fr))}.registrationTeam{padding:8px}.rankHead,.rankLine{grid-template-columns:34px 1fr 1fr 1fr;padding:8px;gap:5px;font-size:12px}#liveRank.screenRank{top:auto;bottom:8px;left:8px;right:8px;width:auto;height:164px}.liveBoard{grid-template-columns:1fr 1fr;gap:5px;padding:8px}.liveBoard .liveRoster{grid-column:2;grid-row:1/span 5;max-height:145px;overflow:auto}.liveBoard .broadcastRanking,.liveBoard>small{display:none}.liveBoard h2{font-size:19px}}
#countdown{position:fixed;inset:0;z-index:12;display:grid;place-items:center;pointer-events:auto;overflow:hidden;background:radial-gradient(ellipse at center,var(--cd-bg),#030607 76%);color:var(--cd-accent);text-align:center}#countdown.hidden{display:none}#countdown.go{pointer-events:none;animation:cdGo .65s ease-out both}#countdown .cdBody{position:relative;width:min(580px,94vw);display:grid;justify-items:center;gap:12px;padding:24px 12px}#countdown .cdTitle{font-size:clamp(15px,2.5vw,28px);font-weight:800;letter-spacing:.22em}#countdown .cdSubtitle{color:var(--cd-accent);opacity:.85;font-size:13px;letter-spacing:.16em}#countdown .cdDigits{position:relative;display:grid;place-items:center;width:min(340px,68vw,48vh);aspect-ratio:1;border:3px solid var(--cd-accent);box-shadow:0 0 30px var(--cd-glow),inset 0 0 35px #0008;background:linear-gradient(145deg,#ffffff09,#0007);margin:8px 0}#countdown .cdNumber{font:900 clamp(110px,25vw,220px)/.86 monospace;letter-spacing:-.07em;margin-left:-.07em;text-shadow:4px 6px 0 #0009,0 0 26px var(--cd-glow);animation:cdBeat .78s ease-out both}#countdown .cdDetail{font-size:11px;letter-spacing:.23em;opacity:.8}#countdown .cdBars{width:min(340px,68vw);display:grid;grid-template-columns:repeat(5,1fr);gap:5px}#countdown .cdBars i{height:6px;background:var(--cd-accent);box-shadow:0 0 9px var(--cd-glow)}#countdown .cdBars i.off{opacity:.15}#countdown .cdMotif{width:100%;height:36px;max-width:380px;opacity:.8}
#countdown.hospital{--cd-bg:#244337;--cd-accent:#c5ffd2;--cd-glow:#6dcf94}#countdown.hospital .cdDigits{border-radius:9px;border-width:5px;outline:1px solid #91b9a5;outline-offset:7px}#countdown.hospital .cdNumber{font-family:monospace;text-shadow:3px 5px #284c3c,0 0 20px #8be2b0}
#countdown.sewer{--cd-bg:#24343d;--cd-accent:#f6ce65;--cd-glow:#bb8b39}#countdown.sewer .cdDigits{border:12px solid transparent;border-image:repeating-linear-gradient(135deg,#dab54b 0 12px,#252a27 12px 24px) 12;background:#0b161b}#countdown.sewer .cdNumber{color:#e5c16a;text-shadow:3px 5px #5b4621,0 0 22px #f0be5266}
#countdown.hotel{--cd-bg:#492e22;--cd-accent:#ffe0a0;--cd-glow:#bc884b}#countdown.hotel .cdDigits{border:7px double #cf9e58;border-radius:48% 48% 8px 8px;background:radial-gradient(ellipse,#6b3528,#291612);box-shadow:0 0 35px #c78c4877,inset 0 0 30px #090605}#countdown.hotel .cdNumber{font-family:Georgia,serif;text-shadow:3px 5px #5c3924,0 0 20px #f1c775}
#countdown.morgue{--cd-bg:#263645;--cd-accent:#e0efff;--cd-glow:#94b9ed}#countdown.morgue .cdDigits{border:6px ridge #b8c9e1;box-shadow:0 0 36px #99bbec66,inset 0 0 48px #e1efff18;background:repeating-linear-gradient(0deg,#a5c1de0e 0 1px,#0000 1px 14px)}#countdown.morgue .cdNumber{color:#e7f1ff;text-shadow:3px 5px #54667a,0 0 25px #98b9e8}
#countdown.lab{--cd-bg:#2f4127;--cd-accent:#d2ff8d;--cd-glow:#a3d660}#countdown.lab .cdDigits{clip-path:polygon(14% 0,86% 0,100% 14%,100% 86%,86% 100%,14% 100%,0 86%,0 14%);border:4px solid #b4da75;background:repeating-linear-gradient(0deg,#d5ff9b12 0 2px,#071008 2px 5px)}#countdown.lab .cdNumber{color:#c6ff7d;text-shadow:4px 5px #324e21,0 0 25px #a1e850}
@keyframes cdBeat{0%{transform:scale(1.2);opacity:.35}25%{transform:scale(1);opacity:1}100%{transform:scale(.97);opacity:1}}@keyframes cdGo{0%,60%{opacity:1}100%{opacity:0}}#countdown.go .cdNumber{font-size:clamp(60px,15vw,140px);letter-spacing:.02em}
#pushBtn{position:absolute;right:144px;bottom:132px;z-index:6;width:80px;height:68px;border:2px solid #df6765;border-radius:12px;background:#4d2225ee;color:#ffe3d9;display:grid;place-content:center;gap:1px;padding:5px;touch-action:manipulation;box-shadow:0 0 18px #d33b425e;letter-spacing:0}#pushBtn .pushIcon{font-size:25px;line-height:1}#pushBtn b{font-size:12px}#pushBtn small{font-size:9px;max-width:70px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}#pushBtn.hidden{display:none}#pushBtn:disabled{opacity:.48;box-shadow:none}#rank .deathTotal{font-size:11px;color:#e8a59c;margin-left:6px}.rankHead,.rankLine{grid-template-columns:64px 1fr 1fr .65fr 1.2fr}.liveBoard .rankHead,.liveBoard .rankLine{grid-template-columns:22px .8fr 1fr .55fr}.liveBoard .rankHead span:last-child,.liveBoard .rankLine span:last-child{display:none}.deathCol{color:#efa99f;text-align:center;font-variant-numeric:tabular-nums}@media(max-width:850px){.rankHead,.rankLine{grid-template-columns:30px .8fr 1fr .6fr 1fr;gap:4px;padding:7px;font-size:11px}}@media(max-width:360px){#pushBtn{right:112px;bottom:112px;width:67px;height:61px}}
</style></head><body><canvas id="view"></canvas><header class="top"><strong>THE DARK MAZE <small id="mode"></small><small style="font-size:9px;opacity:.65"> · 2.27.1</small></strong><span class="clock" id="clock">00:00.00</span><div class="line"><button id="audio">SOUND ON</button><button id="fs">⛶</button><button id="back" class="hidden">LOBBY</button></div></header><div id="menu"></div><aside id="operator" class="hidden"></aside><div id="hud" class="hidden"></div><div id="liveRank" class="screenRank hidden"></div><div id="stick" class="hidden"><div id="knob"></div></div><button id="callBtn" class="hidden" type="button" aria-label="Call teammates"><span class="callIcon">◖))</span><b>I'M HERE!</b><small id="callTime">READY</small></button><button id="pushBtn" type="button" class="hidden" aria-label="Push teammate"><span class="pushIcon">↠</span><b>PUSH</b><small id="pushTime">READY</small></button><button id="sprintBtn" type="button" class="hidden" aria-label="Sprint"><span class="bolt">ϟ</span><b>SPRINT</b><small id="sprintTime">READY</small></button><button id="breakBtn" type="button" class="hidden" aria-label="Break wall"><span class="tool">⛏</span><b>BREAK</b><small id="breakCount">1 BLOCK</small></button><div id="reward" class="hidden"></div><div id="victory" class="hidden" aria-live="polite"></div><div id="countdown" class="hidden" aria-live="polite"></div><div id="scare" class="hidden"></div><div id="notice"></div><script>
'use strict';
const $=s=>document.querySelector(s), C=$('#view'),ctx=C.getContext('2d'),menu=$('#menu'),op=$('#operator'),hud=$('#hud'),stick=$('#stick'),knob=$('#knob'),notice=$('#notice'), role=new URLSearchParams(location.search).get('role')||'player', names=['RED','BLUE','GREEN','YELLOW','PURPLE','ORANGE','PINK','CYAN','WHITE','BLACK'],colors=['#e85b59','#629cfc','#60c895','#edc15d','#b58af5','#f18d4e','#e68cb1','#66d9de','#dddfe7','#8d96a8'];
let S={phase:'lobby',teams:names.map((name,i)=>({name,color:colors[i],count:0,members:[]})),records:{}},socket,token=localStorage.getItem('darkMazeToken')||'',pin=sessionStorage.getItem('mazePin')||'',authed=false,connected=false,selected=0,practice=null,uiKey='',lastEvent='',lastPickup='',audioCtx=null,muted=false,dx=0,dy=0,keys={},lastFoot=0,W=1,H=1, last=performance.now(), cam=null, lastWorld=null, ambient=null,callPending=0,callSentUntil=0,practiceMap=0,snapshotAt=performance.now();
$('#mode').textContent=role==='admin'?' / CONTROL':role==='screen'?' / BROADCAST':' / SURVIVAL';
const esc=s=>String(s??'').replace(/[&<>"']/g,x=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[x]));
const fmt=t=>{if(t==null)return 'DNF';let ms=Math.max(0,Math.round(t*1000));return String(Math.floor(ms/60000)).padStart(2,'0')+':'+String(Math.floor(ms/1000)%60).padStart(2,'0')+'.'+String(ms%1000).padStart(3,'0')};
function send(o){if(socket?.readyState===1)socket.send(JSON.stringify(o))}
function connect(){socket=new WebSocket((location.protocol==='https:'?'wss://':'ws://')+location.host+'/ws');socket.onopen=()=>{connected=true;send({type:'hello',role,token,pin});notice.textContent='CONNECTED'};socket.onmessage=e=>{let m=JSON.parse(e.data);if(m.type==='state'){let old=S;captureMotion(old,m.data,performance.now());S=m.data;snapshotAt=performance.now();authed=true;if(role==='admin'&&S.phase==='running'&&S.round_serial!==old.round_serial){nextMapChoices[S.active]='auto';op.dataset.key=''}if(old.phase==='finished'&&S.phase==='lobby'&&!practice)stopVictoryAudio();if(!S.me&&token&&role==='player'){token='';localStorage.removeItem('darkMazeToken')}if(practice&&S.phase==='running'&&S.me?.team===S.active){practice=null;cam=null;uiKey='';clearVictory();clearEffects();release();keys={}}if(old.phase==='running'&&S.phase!=='running'&&!practice&&(role==='screen'||role==='admin'||S.me?.team===old.active)){clearEffects();release();let r=S.records[old.active];if(r?.seconds!=null&&(role==='screen'||role==='player'&&S.me?.team===old.active&&!practice))celebrateEscape(r.winner,r.seconds)}if(S.phase==='running'&&(old.phase!=='running'||old.active!==S.active||old.round_serial!==S.round_serial)&&(role==='screen'||S.me?.team===S.active)){clearVictory();clearEffects();release();keys={};cam=null;lastEvent='';lastPickup='';cdKey='';cdWasActive=false;cdGoUntil=0}if(role==='player'&&!practice&&S.phase==='running'&&S.me?.team===S.active&&!S.me.dead&&!(S.countdown>0))hearTeamCalls(S.calls);if(S.phase==='running'&&S.me?.team===S.active&&S.me?.pickup&&S.me.pickup.id!==lastPickup){lastPickup=S.me.pickup.id;if(!practice&&!(S.countdown>0)&&S.me.pickup.age<1.2)playPickupAudio()}if(S.phase==='running'&&S.me?.team===S.active&&S.me?.event&&S.me.event.id!==lastEvent){lastEvent=S.me.event.id;let ev=S.me.event;if(!practice&&!(S.countdown>0)&&((ev.age||0)<1.2||S.me.dead>0&&ev.kind.startsWith('caught')))scare(ev.kind)}updateUI()}else if(m.type==='raid_ack'){notice.textContent='ONI RUSH · 공격 시작';if($('#raidStatus'))$('#raidStatus').textContent='공격 시작'}else if(m.type==='relocate_ack'){notice.textContent='이동 완료 · '+Math.floor(m.x)+', '+Math.floor(m.y);if(role==='admin'&&$('#moveStatus'))$('#moveStatus').textContent=notice.textContent}else if(m.type==='joined'){token=m.token;localStorage.setItem('darkMazeToken',token)}else if(m.type==='call_ack'){playTeamCallAudio();callPending=0;if(S.me)S.me.call_cd=20;callSentUntil=performance.now()+1300;updateCallButton()}else if(m.type==='call_denied'){callPending=0;updateCallButton()}else if(m.type==='left'){token='';localStorage.removeItem('darkMazeToken');uiKey='';clearEffects()}else if(m.type==='error'){notice.textContent=m.message;if(role==='admin'&&$('#moveStatus'))$('#moveStatus').textContent=m.message;if(m.auth){authed=false;pin='';sessionStorage.removeItem('mazePin');uiKey='';updateUI()}}};socket.onclose=()=>{connected=false;release();keys={};notice.textContent='RECONNECTING…';setTimeout(connect,1500)}}
function wallTarget(w,p){if(!w||!p)return null;let x=Math.floor(p.x),y=Math.floor(p.y),dx=Math.cos(p.angle||0),dy=Math.sin(p.angle||0);if(Math.abs(dx)>=Math.abs(dy))x+=dx>=0?1:-1;else y+=dy>=0?1:-1;return x>0&&y>0&&y<w.grid.length-1&&x<w.grid[y].length-1&&w.grid[y][x]===1&&Math.hypot(x+.5-p.x,y+.5-p.y)<=1.48?{x,y}:null}
function updateBreakButton(){let b=$('#breakBtn'),p=practice?.me||livePlayer(),w=practice?.world||S.world,active=role==='player'&&(!!practice||(connected&&S.phase==='running'&&p?.team===S.active&&!!w));b.classList.toggle('hidden',!active||!p?.blocks);if(!active||!p?.blocks)return;b.disabled=!!(p.dead||p.breaking||(!practice&&S.countdown>0)||!wallTarget(w,p));$('#breakCount').textContent=p.breaking?'BREAKING…':p.blocks+' BLOCK'+(p.blocks>1?'S':'')}
function startBreak(){let p=practice?.me||S.me,w=practice?.world||S.world,target=wallTarget(w,p);if(!p?.blocks||p.dead||p.breaking||!target)return;if(practice){p.angle=Math.atan2(target.y+.5-p.y,target.x+.5-p.x);p.breaking={...target,remaining:1.2};release();updateBreakButton()}else send({type:'break'})}
$('#breakBtn').onclick=startBreak;
function updatePushButton(){let b=$('#pushBtn');if(practice){b.classList.remove('hidden');b.disabled=!!practice.me.dead;$('#pushTime').textContent='NO COOLDOWN';return}let p=livePlayer(),target=practice?practicePushTarget():S.push_targets?.[0],active=role==='player'&&(!!practice||(connected&&S.phase==='running'&&p?.team===S.active&&!(S.countdown>0))),cd=p?.push_cd||0;b.classList.toggle('hidden',!active||!p||!!p.dead||(!target&&!cd));b.disabled=!!(!active||!p||p.dead||p.pushed||p.breaking||cd>0||!target);$('#pushTime').textContent=cd>0?Math.ceil(cd)+'s':target?.name||'READY'}
$('#pushBtn').onclick=()=>{let b=$('#pushBtn');if(b.disabled||b.classList.contains('hidden'))return;if(practice){practicePush();return}let q=S.push_targets?.[0];if(q)send({type:'push',slot:q.slot})};
function updateSprintButton(){let b=$('#sprintBtn'),p=practice?.me||livePlayer(),active=role==='player'&&(!!practice||(connected&&S.phase==='running'&&p?.team===S.active&&!!S.world)),run=p?.sprint||0,cd=p?.sprint_cd||0;b.classList.toggle('hidden',!active||!p||!!p.dead||!(p.threat||run>0||cd>0));b.classList.toggle('running',run>0);b.disabled=!!(!active||!p||p.dead||p.pushed||p.breaking||!p.threat||cd>0);$('#sprintTime').textContent=run>0?Math.ceil(run)+'s RUN':cd>0?Math.ceil(cd)+'s':p?.threat?'READY':'SAFE'}
function startSprint(){let p=practice?.me||livePlayer();if(!p||p.dead||p.pushed||p.breaking||!p.threat||p.sprint_cd>0)return;if(practice){p.sprint=4;p.sprint_cd=19;updateSprintButton()}else send({type:'sprint'})}
$('#sprintBtn').onclick=startSprint;
let teamCallBuffer=null,teamCallLoading=null,teamCallGeneration=0,teamCallSources=new Set(),heardCalls=new Set();
function loadTeamCallAudio(){if(!audioCtx)return Promise.resolve(null);if(teamCallBuffer)return Promise.resolve(teamCallBuffer);if(!teamCallLoading)teamCallLoading=fetch('/audio/team-call.mp3?v=2264').then(r=>{if(!r.ok)throw Error('team call audio');return r.arrayBuffer()}).then(raw=>audioCtx.decodeAudioData(raw)).then(b=>teamCallBuffer=b).catch(()=>{teamCallLoading=null;return null});return teamCallLoading}
function stopTeamCallAudio(){teamCallGeneration++;for(let q of teamCallSources){try{q.src.stop()}catch(e){}q.src.disconnect();q.gain.disconnect()}teamCallSources.clear()}
function playTeamCallAudio(){if(!audioCtx||muted)return;let id=teamCallGeneration;loadTeamCallAudio().then(buffer=>{if(!buffer||muted||id!==teamCallGeneration||audioCtx.state!=='running')return;let src=audioCtx.createBufferSource(),gain=audioCtx.createGain();src.buffer=buffer;src.loop=false;gain.gain.value=.8;src.connect(gain).connect(audioCtx.destination);let q={src,gain};teamCallSources.add(q);src.onended=()=>{if(teamCallSources.delete(q)){src.disconnect();gain.disconnect()}};src.start()})}
function hearTeamCalls(calls){for(let c of calls||[]){if(heardCalls.has(c.id))continue;heardCalls.add(c.id);if(c.remaining>1.8)playTeamCallAudio()}if(heardCalls.size>256)heardCalls=new Set((calls||[]).map(c=>c.id))}
function updateCallButton(){let b=$('#callBtn'),p=practice?.me||livePlayer(),active=role==='player'&&(!!practice||(connected&&S.phase==='running'&&p?.team===S.active&&!!S.world));b.classList.toggle('hidden',!active);if(!active)return;let cd=Math.ceil(p.call_cd||0),pending=performance.now()<callPending;b.disabled=!!(cd||p.dead||pending||(!practice&&S.countdown>0));$('#callTime').textContent=p.dead?'RESPAWNING':pending?'SENDING…':cd?cd+'s':'READY'}
$('#callBtn').onclick=()=>{let b=$('#callBtn');if(b.disabled||b.classList.contains('hidden'))return;if(practice){playTeamCallAudio();practice.me.call_cd=20;callSentUntil=performance.now()+1300;updateCallButton();return}callPending=performance.now()+1000;send({type:'call'});updateCallButton()};
function clearEffects(preserveVictory=false){stopPushAudio();stopTeamCallAudio();heardCalls.clear();stopWallBreakAudio();stopRespawnAudio();if(!preserveVictory)stopVictoryAudio();stopAmbientAudio();stopPickupAudio();stopSirenAudio();stopOniAudio();stopMonsterAudio();stopDeathAudio();stopHandsAudio();stopFaceAudio();shoveShakeUntil=0;callPending=0;callSentUntil=0;clearTimeout(scareTimer);clearTimeout(toastTimer);$('#scare').classList.add('hidden');$('#scare').innerHTML='';$('#reward').classList.add('hidden')}
let victoryTimer=0;
function clearVictory(stopMusic=true){if(stopMusic)stopVictoryAudio();clearTimeout(victoryTimer);let e=$('#victory');e.classList.remove('trainingVictory');e.classList.add('hidden');e.innerHTML=''}
let victoryBuffer=null,victoryLoading=null,victorySource=null,victoryGain=null,victoryGeneration=0;
function loadVictoryAudio(){if(!audioCtx)return Promise.resolve(null);if(victoryBuffer)return Promise.resolve(victoryBuffer);if(!victoryLoading)victoryLoading=fetch('/audio/victory.mp3?v=2260').then(r=>{if(!r.ok)throw Error('victory');return r.arrayBuffer()}).then(raw=>audioCtx.decodeAudioData(raw)).then(b=>victoryBuffer=b).catch(()=>{victoryLoading=null;return null});return victoryLoading}
function stopVictoryAudio(){victoryGeneration++;if(victorySource){try{victorySource.stop()}catch(e){}victorySource.disconnect();victorySource=null}if(victoryGain){victoryGain.disconnect();victoryGain=null}}
function playEscapeCelebration(){stopVictoryAudio();if(!audioCtx||muted)return;let generation=victoryGeneration;loadVictoryAudio().then(buffer=>{if(!buffer||muted||generation!==victoryGeneration||audioCtx.state!=='running')return;let src=audioCtx.createBufferSource(),gain=audioCtx.createGain();src.buffer=buffer;src.loop=false;gain.gain.value=.85;src.connect(gain).connect(audioCtx.destination);victorySource=src;victoryGain=gain;src.onended=()=>{if(victorySource===src){src.disconnect();gain.disconnect();victorySource=null;victoryGain=null}};src.start()})}
function celebrateEscape(winner,seconds,training=false){
 clearVictory();clearEffects();release();let e=$('#victory');if(training)e.classList.add('trainingVictory');let sparks=Array.from({length:26},(_,i)=>'<i class="spark" style="--x:'+((i*37+11)%98)+'%;--y:'+((i*19+7)%90)+'%;--delay:'+((i%7)*.19)+'s"></i>').join('');
 e.innerHTML=sparks+'<div class="gate"></div><h2>'+(training?'ESCAPED!':'TEAM ESCAPED!')+'</h2><p>'+(training?'TRAINING COMPLETE':esc(winner)+' · FIRST TO ESCAPE')+'</p><small>TIME · '+fmt(seconds)+'</small>'+(training?'<button id="victoryContinue" type="button">BACK TO LOBBY / 돌아가기</button>':'');e.classList.remove('hidden');if(training){$('#victoryContinue').onclick=clearVictory}else victoryTimer=setTimeout(()=>clearVictory(false),4500);playEscapeCelebration()
}
function rankingRows(){return S.leaderboard||[]}
function exportRecords(){let rows=[['Rank','Team','Map','Time (seconds)','Winner','Deaths','Status']];rankingRows().forEach(r=>rows.push([r.rank??'',names[r.team],(S.teams[r.team].map??-1)+1,r.seconds??'',r.winner,r.deaths??0,r.status]));let csv=rows.map(r=>r.map(x=>'"'+String(x??'').replace(/^([\s\uFEFF]*[=+@\-])/,"'$1").replace(/"/g,'""')+'"').join(',')).join('\r\n');let u=URL.createObjectURL(new Blob(['\ufeff',csv],{type:'text/csv;charset=utf-8'}));let a=document.createElement('a');a.href=u;a.download='THE_DARK_MAZE_results.csv';a.click();setTimeout(()=>URL.revokeObjectURL(u),1000)}
function ranks(){let records=rankingRows();return '<div id="rank"><small>LEADERBOARD / 기록</small>'+(records.length?records.map(r=>'<div><b style="color:'+colors[r.team]+'">'+(r.rank??'—')+'. '+names[r.team]+'</b><span>'+fmt(r.seconds)+' <small class="deathTotal">☠ '+(r.deaths??0)+'</small></span></div>').join(''):'<div>NO RECORDS YET</div>')+'</div>'}
function broadcastMode(){let m=S.broadcast?.mode||'auto';if(m==='overview')m='auto';return m==='auto'?(S.phase==='running'?'auto':S.phase==='finished'?'results':'lobby'):m}
function rankingTable(all=true){let rr=rankingRows(),done=new Set(rr.map(r=>r.team)),rows=rr.map(r=>({team:r.team,rank:r.rank,seconds:r.seconds,winner:r.winner,deaths:r.deaths??0,status:r.status}));if(all)S.teams.forEach((t,i)=>{if(!done.has(i))rows.push({team:i,rank:null,seconds:null,winner:'',deaths:null,status:S.phase==='running'&&S.active===i?'LIVE':'WAITING'})});return '<div class="broadcastRanking"><div class="rankHead"><span>RANK</span><span>TEAM</span><span>CLEAR TIME</span><span class="deathCol">DEATHS</span><span>FIRST ESCAPE</span></div>'+rows.map(r=>'<div class="rankLine '+(r.rank===1?'first':'')+'"><b class="rankNo">'+(r.rank??'—')+'</b><b style="color:'+colors[r.team]+'">'+names[r.team]+'</b><strong>'+(r.status==='CLEAR'?fmt(r.seconds):r.status)+'</strong><span class="deathCol">'+(r.deaths??'—')+'</span><span>'+esc(r.status==='CLEAR'?r.winner:'—')+'</span></div>').join('')+'</div>'}
function raidControls(){return '<section class="director"><small>OPERATOR ATTACK / ONI RUSH</small><div class="line"><button data-raid="right" class="'+(raidDirection==='right'?'primary':'')+'">→</button><button data-raid="left" class="'+(raidDirection==='left'?'primary':'')+'">←</button><button data-raid="down" class="'+(raidDirection==='down'?'primary':'')+'">↓</button><button data-raid="up" class="'+(raidDirection==='up'?'primary':'')+'">↑</button></div><button id="raidToggle" '+(S.phase!=='running'?'disabled':'')+' class="'+(raidMode?'primary':'')+'">'+(raidMode?'CANCEL / 취소':'ONI RUSH / 돌진 공격')+'</button><small>방향 지정 → 공격할 줄 클릭 · 3초 경고 후 일직선 돌진</small><div id="raidStatus" class="moveStatus">대기 중</div></section>'}
function relocationControls(){return '<section class="director"><small>MAP EDITOR / 위치 이동</small><button id="relocateToggle" type="button" '+(S.phase!=='running'?'disabled':'')+' class="'+(moveMode?'primary':'')+'">'+(moveMode?'MOVE ON · 이동 모드 종료':'MOVE / 참가자·괴물 옮기기')+'</button><small>이동 모드에서 지도 위 번호 또는 괴물을 드래그하거나, 선택 후 통로를 클릭하세요.</small><div id="moveStatus" class="moveStatus">이동 횟수 '+(S.relocations||0)+'</div></section>'}
function lightingControls(){let on=!!S.lights_on,active=S.phase==='running';return '<section class="director"><small>PLAYER ASSIST / 참가자 시야 지원</small><button data-lights="'+(!on)+'" '+(!active?'disabled':'')+' class="'+(on?'primary':'')+'">'+(on?'LIGHTS OFF / 어둠 복구':'LIGHTS ON / 맵 밝히기')+'</button><small>'+(on?'현재 경기 팀 전원에게 조명 적용 중':'현재 경기 팀 전원 · 화면 내 미로 밝히기')+'</small></section>'}
function broadcastControls(){let mode=S.broadcast?.mode||'auto',active=S.phase==='running',slots=S.teams[S.active]?.members||[];return '<section class="director"><small>LIVE DIRECTOR / 참가자 시야 중계</small><small>전체 밝은 맵은 이 운영자 화면에만 표시됩니다.</small><div class="line">'+[['auto','AUTO · 참가자 시야'],['lobby','참가 현황'],['results','순위표']].map(([m,n])=>'<button data-broadcast="'+m+'" '+(m==='overview'&&!active?'disabled':'')+' class="'+(mode===m?'selected':'')+'">'+n+'</button>').join('')+'</div>'+(active?'<b style="color:'+colors[S.active]+'">'+names[S.active]+' TEAM · 참가자 추적</b><div class="directorSlots">'+slots.map(p=>'<button data-follow="'+p.slot+'" class="'+(mode==='follow'&&S.broadcast.slot===p.slot?'selected':'')+'">'+(p.slot+1)+'. '+esc(p.name)+'</button>').join('')+'</div>':'<small>경기 시작 시 해당 팀 자동 중계</small>')+'</section>'}
let directorSlot=null,directorSince=0,directorTeam=null,directorCam=null;
function observedPlayer(now){let ps=S.players||[],mode=broadcastMode();if(mode==='follow')return ps.find(p=>p.slot===S.broadcast.slot)||ps[0]||null;if(mode!=='auto')return null;
 if(directorTeam!==S.round_serial){directorTeam=S.round_serial;directorSlot=null;directorSince=0}
 let previous=ps.find(p=>p.slot===directorSlot);if(previous?.dead>0)return previous;let alive=ps.filter(p=>!p.dead);if(!alive.length)return previous||ps[0]||null;
 let current=alive.find(p=>p.slot===directorSlot),candidate=alive.slice().sort((a,b)=>(Number(b.threat)-Number(a.threat))||(a.distance-b.distance)||(a.slot-b.slot))[0];
 if(!current||now-directorSince>8000&&candidate.slot!==current.slot){directorSlot=candidate.slot;directorSince=now;current=candidate}return current
}
function updateBroadcastUI(){
 let mode=broadcastMode(),live=S.phase==='running'&&['auto','overview','follow'].includes(mode),side=$('#liveRank');menu.classList.add('broadcastMenu');menu.classList.toggle('hidden',live);side.classList.toggle('hidden',!live);
 if(live){let key=JSON.stringify([S.active,S.records,S.broadcast,(S.players||[]).map(p=>[p.slot,p.name,p.dead>0,p.threat,p.deaths,p.online,p.cpu])]);if(side.dataset.key!==key){side.dataset.key=key;side.innerHTML='<div class="liveBoard"><div class="liveTag"><i></i> LIVE · MATCH '+(Object.keys(S.records).length+1)+'</div><h2 style="color:'+colors[S.active]+'">'+names[S.active]+' TEAM</h2><div class="liveMapName">'+esc(S.world?.theme)+' · '+environment(S.world?.theme).label+'</div><div id="observerName" class="observerName">CAMERA · FOLLOW</div><div id="observerEffects" class="observerName">PLAYER VIEW</div><div class="liveRoster">'+(S.players||[]).map(p=>'<div data-observed="'+p.slot+'"><b class="slotDot" style="--team:'+colors[S.active]+'">'+(p.slot+1)+'</b><span><b>'+esc(p.name)+'</b><small>'+ (p.dead?'RESPAWNING':p.threat?'CHASED':p.online||p.cpu?'EXPLORING':'OFFLINE')+'</small></span><strong>'+p.deaths+' ☠</strong></div>').join('')+'</div><small>LIVE STANDINGS</small>'+rankingTable(false)+'</div>'}return}
 side.dataset.key='';
 let key=JSON.stringify([mode,S.phase,S.active,S.teams.map(t=>[t.count,t.online,t.cpu_count]),S.records]);if(uiKey===key)return;uiKey=key;
 let total=S.teams.reduce((n,t)=>n+t.count,0),online=S.teams.reduce((n,t)=>n+(t.online||0),0),cpu=S.teams.reduce((n,t)=>n+(t.cpu_count||0),0),complete=rankingRows().filter(r=>r.status==='CLEAR').length;
 if(mode==='results'){
  menu.innerHTML='<div class="broadcastHead"><small>KNU · THE DARK MAZE</small><h2>'+(Object.keys(S.records).length===10?'FINAL RANKING':'TEAM RANKING')+'</h2><p>'+Object.keys(S.records).length+' / 10 TEAMS FINISHED · '+complete+' CLEARED</p></div>'+(S.phase==='finished'&&S.active!=null?'<div class="lastResult" style="--team:'+colors[S.active]+'"><b>'+names[S.active]+' · '+fmt(S.records[S.active]?.seconds)+'</b><span>'+esc(S.records[S.active]?.winner||'')+'</span></div>':'')+rankingTable(true);
 }else{
  menu.innerHTML='<div class="broadcastHead"><small>KNU · AFTER DARK · SEASON 01</small><h2>THE DARK MAZE</h2><p>REGISTRATION / 실시간 참가 현황</p></div><div class="registrationLayout"><div class="qrPanel"><img id="qr" src="/qr"><b>SCAN TO JOIN</b><small>참가 QR코드</small><div class="registrationTotal"><strong>'+total+'</strong><span> / 70</span></div><small>CONNECTED '+online+' · CPU '+cpu+'</small></div><div class="registrationTeams">'+S.teams.map((t,i)=>'<div class="registrationTeam" style="--team:'+colors[i]+'"><div><b>'+t.name+'</b><strong>'+t.count+' / 7</strong></div><div class="seatRow">'+Array.from({length:7},(_,j)=>'<i class="'+(j<t.count?'occupied':'')+'"></i>').join('')+'</div><small>'+(S.records[i]?S.records[i].seconds==null?'DNF':'CLEAR':S.phase==='running'&&S.active===i?'LIVE':t.count===7?'READY':'JOINING')+' · '+(t.online||0)+' ONLINE'+(t.cpu_count?' · '+t.cpu_count+' CPU':'')+'</small></div>').join('')+'</div></div><small class="registrationFooter">SEVEN ENTER. ONE MUST ESCAPE. · '+Object.keys(S.records).length+' / 10 ROUNDS FINISHED</small>';
 }
}
let screenFocus=null,screenEvent=null;
function drawBroadcast(now){
 let mode=broadcastMode(),w=S.world;if(S.phase!=='running'||!w||!['auto','follow'].includes(mode)){if(screenFocus!==null){screenFocus=null;screenEvent=null;clearEffects(S.phase==='finished')}backdrop();return}
 let wide=W>850,side=wide?Math.min(360,W*.28):0,vw=W-side,vh=H-(wide?0:180),p=observedPlayer(now);
 if(!p){backdrop();return}
 let focus=S.round_serial+':'+S.active+':'+p.slot,changed=screenFocus!==focus;
 if(changed){screenFocus=focus;screenEvent=null;directorCam=null;clearEffects()}
 let age=Math.max(0,(now-snapshotAt)/1000),me={...smoothEntity(p,'players'+p.slot,now,w.grid)};for(let k of ['light','boost','shield','overview','sprint','dead','shove','pushed'])me[k]=Math.max(0,(me[k]||0)-age);
 if(p.event&&p.event.id!==screenEvent){screenEvent=p.event.id;let eventAge=(p.event.age||0)+age,kind=p.event.kind;if((!changed&&eventAge<1)||(me.dead>0&&kind.startsWith('caught'))||(changed&&eventAge<.25))scare(kind,true)}
 // Use the participant renderer in a phone-sized viewport, scaled for the projector.
 // No spectator mini-map, no unrestricted world view, no hidden object markers.
 let pw=390,ph=844,scale=Math.max(.01,Math.min((vw-20)/pw,(vh-108)/ph)),px=(vw-pw*scale)/2,py=76+(vh-98-ph*scale)/2;
 let t=Math.min(72,Math.max(42,Math.min(pw,ph)/8.5))*(me.light>0?.67:1),cx=pw/2-me.x*t,cy=ph/2-me.y*t;
 if(!directorCam||directorCam.t!==t||Math.hypot(directorCam.x-cx,directorCam.y-cy)>t*4)directorCam={t,x:cx,y:cy};else{directorCam.x+=(cx-directorCam.x)*.16;directorCam.y+=(cy-directorCam.y)*.16}cx=directorCam.x;cy=directorCam.y;
 let savedW=W,savedH=H;ctx.save();try{
  ctx.beginPath();ctx.rect(px,py,pw*scale,ph*scale);ctx.clip();ctx.translate(px,py);ctx.scale(scale,scale);W=pw;H=ph;
  ctx.fillStyle='#020404';ctx.fillRect(0,0,pw,ph);
  let nearby=(S.players||[]).filter(q=>q.slot!==p.slot&&!q.dead&&p.nearby_slots?.includes(q.slot));
  drawPlayerScene(w,me,t,cx,cy,now,(S.mobs||[]).map(q=>smoothEntity(q,'mobs'+q.id,now,w.grid)),nearby.map(q=>smoothEntity(q,'players'+q.slot,now,w.grid)),me.moving);
  let ct=t,xx=cx,yy=cy;if(me.overview>0&&!me.dead){mapReveal(w,me,t,cx,cy,now,(S.mobs||[]).map(q=>smoothEntity(q,'mobs'+q.id,now,w.grid)));let n=w.grid.length,full=Math.max(3,Math.min((W-24)/n,(H-230)/n)),u=Math.max(0,Math.min(1,(5-me.overview)/.32,me.overview/.35)),f=u*u*(3-2*u);ct=t+(full-t)*f;xx=cx+((W-full*n)/2-cx)*f;yy=cy+((H-full*n)/2-cy-10)*f}
  drawRaid(w,ct,xx,yy,now,me);drawCalls(me,ct,xx,yy,now,p.calls||[]);
 }finally{W=savedW;H=savedH;ctx.restore()}
 ctx.save();ctx.strokeStyle='#34433b';ctx.strokeRect(px-.5,py-.5,pw*scale+1,ph*scale+1);ctx.fillStyle='#e8e9db';ctx.font='bold 15px system-ui';ctx.textAlign='left';ctx.textBaseline='alphabetic';ctx.fillText('PLAYER VIEW · '+p.name,20,70);ctx.restore();
 let label=$('#observerName');if(label)label.textContent='CAMERA · '+p.name;let fx=$('#observerEffects');if(fx)fx.textContent=me.dead?'RESPAWN '+Math.ceil(me.dead)+'s':(me.lights_on?'LIGHTS ON':me.light?'LIGHT '+Math.ceil(me.light)+'s':'NORMAL VISION')+(me.overview?' · MAP REVEAL '+Math.ceil(me.overview)+'s':'')+(me.sprint?' · SPRINT '+Math.ceil(me.sprint)+'s':'');
 for(let el of $('#liveRank').querySelectorAll('[data-observed]'))el.classList.toggle('focused',Number(el.dataset.observed)===p.slot)
}
function teamButtons(){return '<div class="teams">'+S.teams.map((t,i)=>'<button class="team '+(selected===i?'selected':'')+'" style="--c:'+colors[i]+'" data-team="'+i+'" '+(t.count>=7||S.records[i]||S.phase==='running'&&S.active===i?'disabled':'')+'><b>'+t.name+'</b><span>'+t.count+'/7</span></button>').join('')+'</div>'}
function title(){return '<div class="eyebrow">KNU · AFTER DARK · SEASON 01</div><h1>THE DARK<br>MAZE</h1><small>SEVEN ENTER. ONE MUST ESCAPE.</small>'}
function practiceChoices(){let themes=['WARD 09','SUBLEVEL 4','ASHEN HOTEL','THE MORGUE','BLACKSITE'];return '<label for="practiceMap" style="font-size:12px;color:#c4d9d5">TRAINING MAP / 연습 맵</label><select id="practiceMap" aria-label="Training map">'+themes.map((n,i)=>'<option value="'+i+'" '+(practiceMap===i?'selected':'')+'>'+n+' · '+environment(n).label+'</option>').join('')+'</select>'}
function bindPractice(){let el=$('#practiceMap'),btn=$('#practice');if(el)el.onchange=()=>{practiceMap=+el.value};if(btn)btn.onclick=startPractice}
const COUNTDOWN_ART={
 'WARD 09':{cls:'hospital',title:'WARD 09',sub:'EMERGENCY PROTOCOL',detail:'VITAL SIGNS · STANDBY',motif:'<path d="M0 22H70L82 12L93 28L107 3L121 33L132 22H200M220 12V32M210 22H230M250 22H380" stroke="currentColor" stroke-width="3" fill="none"/>'},
 'SUBLEVEL 4':{cls:'sewer',title:'SUBLEVEL 4',sub:'TUNNEL ACCESS',detail:'WARNING · RESTRICTED AREA',motif:'<path d="M0 6H380V30H0Z" stroke="currentColor" fill="none"/><path d="M8 30L28 6M48 30L68 6M88 30L108 6M128 30L148 6M168 30L188 6M208 30L228 6M248 30L268 6M288 30L308 6M328 30L348 6M368 30L380 15" stroke="currentColor" stroke-width="7"/>'},
 'ASHEN HOTEL':{cls:'hotel',title:'ASHEN HOTEL',sub:'THE LAST CHECK-IN',detail:'GUEST ACCESS · AFTER DARK',motif:'<path d="M0 18H146L163 8L180 18L190 4L200 18L217 8L234 18H380M80 26H300" stroke="currentColor" stroke-width="2" fill="none"/><path d="M190 9L199 18L190 27L181 18Z" fill="currentColor"/>'},
 'THE MORGUE':{cls:'morgue',title:'THE MORGUE',sub:'COLD ROOM RELEASE',detail:'TEMPERATURE · BELOW ZERO',motif:'<path d="M0 18H140M240 18H380M190 0V36M174 9L206 27M206 9L174 27M184 5L190 11L196 5M184 31L190 25L196 31" stroke="currentColor" stroke-width="2" fill="none"/>'},
 'BLACKSITE':{cls:'lab',title:'BLACKSITE',sub:'CONTAINMENT BREACH',detail:'EVACUATION SYSTEM · ARMED',motif:'<path d="M0 18H100L115 6H160M220 6H265L280 18H380M160 30H220L232 18L220 6H160L148 18Z" stroke="currentColor" stroke-width="2" fill="none"/><circle cx="190" cy="18" r="8" stroke="currentColor" fill="none"/><circle cx="190" cy="18" r="3" fill="currentColor"/>'}
};
let cdKey='',cdWasActive=false,cdGoUntil=0;
function updateCountdown(){
 let e=$('#countdown'),eligible=S.phase==='running'&&!practice&&(role==='screen'||role==='player'&&S.me?.team===S.active),n=Math.ceil(S.countdown||0),theme=S.world?.theme,art=COUNTDOWN_ART[theme]||COUNTDOWN_ART['WARD 09'];
 if(!eligible){cdKey='';cdWasActive=false;cdGoUntil=0;e.className='hidden';return}
 if(n>0){cdWasActive=true;cdGoUntil=0;release();keys={}}
 else if(cdWasActive){cdWasActive=false;cdGoUntil=performance.now()+650}
 if(n<=0&&performance.now()>=cdGoUntil){cdKey='';e.className='hidden';return}
 let value=n>0?String(n):'GO!',key=theme+'|'+value;
 if(cdKey!==key){cdKey=key;e.className=art.cls+(n<=0?' go':'');e.innerHTML='<div class="cdBody"><div class="cdTitle">'+art.title+'</div><div class="cdSubtitle">'+art.sub+'</div><svg class="cdMotif" viewBox="0 0 380 36" aria-hidden="true">'+art.motif+'</svg><div class="cdDigits"><div class="cdNumber">'+value+'</div></div><div class="cdBars">'+Array.from({length:5},(_,i)=>'<i class="'+(i>=n?'off':'')+'"></i>').join('')+'</div><div class="cdDetail">'+(n>0?art.detail:'FIND THE EXIT')+'</div></div>'}
}
let motion=new Map(),motionAt=0,motionSpan=100;
function smoothEntity(p,key,now,g){let a=motion.get(key);if(!p||!a)return p;let u=Math.max(0,Math.min(1,(now-motionAt)/motionSpan)),x=a.x+(p.x-a.x)*u,y=a.y+(p.y-a.y)*u;if(!valid(g,x,y))return p;return {...p,x,y}}
function captureMotion(old,next,now){let nextMotion=new Map();if(old.phase==='running'&&next.phase==='running'&&old.round_serial===next.round_serial&&next.world){let g=next.world.grid;function add(a,b,key){if(!a||!b||a.dead||b.dead||b.event?.kind==='relocated'&&a.event?.id!==b.event?.id)return;let q=smoothEntity(a,key,now,g);if(Math.hypot(q.x-b.x,q.y-b.y)>1.2||!monsterSees(g,q,b,1.2))return;nextMotion.set(key,{x:q.x,y:q.y})}add(old.me,next.me,'me');for(let [name,arr] of [['mobs',next.mobs||[]],['nearby',next.nearby||[]],['players',next.players||[]]])for(let p of arr){let id=name==='mobs'?p.id:p.slot;add((old[name]||[]).find(v=>(name==='mobs'?v.id:v.slot)===id),p,name+id)}}motionSpan=Math.max(65,Math.min(130,now-motionAt||100));motionAt=now;motion=nextMotion}
function livePlayer(){if(!S.me)return null;let age=Math.max(0,(performance.now()-snapshotAt)/1000),p={...S.me};for(let k of ['light','boost','shield','overview','sprint','sprint_cd','call_cd','dead','immune','push_cd','pushed','shove'])p[k]=Math.max(0,(p[k]||0)-age);return p}
const ADMIN_MAP_NAMES=['WARD 09','SUBLEVEL 4','ASHEN HOTEL','THE MORGUE','BLACKSITE'];let nextMapChoices=Array(10).fill('auto');
function mapChoice(i){return '<label style="display:flex;align-items:center;gap:6px;margin:8px 0 4px;font-size:11px;color:#b9ccc6">NEXT MAP <select aria-label="Next map for '+names[i]+'" data-map-team="'+i+'" style="flex:1;min-width:0;padding:6px;font-size:12px" '+(S.phase==='running'?'disabled':'')+'><option value="auto" '+(nextMapChoices[i]==='auto'?'selected':'')+'>RANDOM / 무작위</option>'+ADMIN_MAP_NAMES.map((name,j)=>'<option value="'+j+'" '+(nextMapChoices[i]===String(j)?'selected':'')+'>'+name+'</option>').join('')+'</select></label>'}
function updateUI(){
 updateCountdown();updateCallButton();updateBreakButton();updateSprintButton();updatePushButton();if(role==='screen'){updateBroadcastUI();return}
 let liveRank=$('#liveRank');liveRank.classList.toggle('hidden',!(role==='screen'&&S.phase==='running'));if(role==='screen'&&S.phase==='running'){let rk=JSON.stringify([S.records,S.active]);if(liveRank.dataset.key!==rk){liveRank.dataset.key=rk;liveRank.innerHTML='<div class="panel" style="width:290px"><small>NOW PLAYING</small><h2 style="color:'+colors[S.active]+'">'+names[S.active]+'</h2>'+ranks()+'</div>'}}let playing=role==='player'&&(practice||S.phase==='running'&&S.me?.team===S.active&&S.world);
 stick.classList.toggle('hidden',!playing||(!practice&&S.countdown>0));hud.classList.toggle('hidden',!playing);$('#back').classList.toggle('hidden',!practice);menu.classList.toggle('hidden',!!playing||((role==='screen'||role==='admin'&&authed)&&S.phase==='running'));
 if(playing){let p=practice?.me||livePlayer();let hkey=JSON.stringify([p.deaths,Math.ceil(p.light||0),Math.ceil(p.boost||0),Math.ceil(p.shield||0),Math.ceil(p.overview||0),Math.ceil(p.dead||0),!!p.lights_on,(practice?.world||S.world).theme]);if(hud.dataset.key!==hkey){hud.dataset.key=hkey;hud.innerHTML='<span>'+esc((practice?.world||S.world).theme)+' · '+environment((practice?.world||S.world).theme).label+'</span><span>DEATHS '+(p.deaths||0)+'</span>'+(p.lights_on?'<span style="border-color:#f6d68a;color:#fff0b0">LIGHTS ON · 운영자 지원</span>':'')+[['light','LIGHT'],['boost','SPEED'],['shield','SHIELD'],['overview','MAP REVEAL']].filter(([k])=>p[k]>0).map(([k,n])=>'<span>'+n+' '+Math.ceil(p[k])+'s</span>').join('')+(p.dead>0?'<span>RESPAWN '+Math.ceil(p.dead)+'s</span>':'')}return}
 let key=JSON.stringify([role,authed,S.phase,S.active,S.me?.name,S.me?.team,S.teams,S.records,selected,S.winner]);
 if(key!==uiKey){uiKey=key;
 if(role==='admin'&&!authed){menu.innerHTML=title()+'<form id="login" class="panel"><h2>CONTROL ROOM</h2><input id="pin" type="password" placeholder="Operator PIN" required><button class="primary">UNLOCK</button></form>';$('#login').onsubmit=e=>{e.preventDefault();pin=$('#pin').value;sessionStorage.setItem('mazePin',pin);send({type:'hello',role,pin})}}
 else if(role==='admin'){menu.innerHTML=title()+ranks()+'<small>SELECT A TEAM IN CONTROL PANEL</small>'}
 else if(role==='screen'){menu.innerHTML=title()+'<div class="screenTitle"><div class="panel" style="width:auto;align-items:center;text-align:center"><img id="qr" src="/qr"><b>SCAN TO ENTER / 참가 QR</b><small>'+esc(location.host)+'</small></div>'+ranks()+'</div>'+(S.phase==='finished'?'<h2 style="color:'+colors[S.active]+'">'+names[S.active]+' · '+fmt(S.records[S.active]?.seconds)+'</h2>':'')}
 else if(!S.me){let old=$('#name')?.value||'';menu.innerHTML=title()+'<form id="join" class="panel"><h2>ENTER THE FACILITY</h2><input id="name" maxlength="24" placeholder="이름 / Your name" required>'+teamButtons()+'<button class="primary">JOIN TEAM / 참가</button>'+practiceChoices()+'<button type="button" id="practice">TRAINING / 연습</button></form>';$('#name').value=old;menu.querySelectorAll('[data-team]').forEach(b=>{b.type='button';b.onclick=()=>{selected=+b.dataset.team;updateUI()}});$('#join').onsubmit=e=>{e.preventDefault();if(!connected){notice.textContent='연결 중입니다.';return}if(S.teams[selected].count>=7||S.records[selected]||S.phase==='running'&&S.active===selected){notice.textContent='다른 팀을 선택해 주세요.';return}send({type:'join',name:$('#name').value,team:selected})};bindPractice()}
 else{menu.innerHTML=title()+'<div class="panel"><small style="color:'+colors[S.me.team]+'">'+names[S.me.team]+' TEAM · '+esc(S.me.name)+'</small><h2>'+(S.records[S.me.team]?'ROUND COMPLETE':'STANDBY / 대기 중')+'</h2><p>'+(S.records[S.me.team]?fmt(S.records[S.me.team]?.seconds)+' · '+(rankingRows().find(r=>r.team===S.me.team)?.rank!=null?'RANK '+rankingRows().find(r=>r.team===S.me.team).rank:'DNF'):'운영자가 팀을 시작할 때까지 기다려 주세요.')+'</p>'+practiceChoices()+'<button id="practice" class="primary">TRAINING / 연습</button></div>'+ranks();bindPractice();if(!S.records[S.me.team]&&!(S.phase==='running'&&S.active===S.me.team)){let btn=document.createElement('button');btn.textContent='LEAVE TEAM / 팀 변경';btn.onclick=()=>{if(confirm('현재 팀에서 나가시겠습니까?'))send({type:'leave'})};$('#practice').after(btn)}}
 }
 op.classList.toggle('hidden',!(role==='admin'&&authed));
 if(role==='admin'&&authed){if(S.phase!=='running'||moveRound!==S.round_id){moveMode=false;moveSelection=null;movePointer=null;raidMode=false;raidHover=null;moveRound=S.round_id}let k=JSON.stringify([S.phase,S.active,S.teams,S.records,S.broadcast,S.lights_on,moveMode,raidMode,raidDirection]);if(op.dataset.key!==k){op.dataset.key=k;op.innerHTML='<small>OPERATOR / 팀 관리</small><div class="line" style="margin:10px 0"><button data-cmd="stop">END / DNF</button><button data-cmd="lobby">LOBBY</button><button data-cmd="reset">RESET</button><button data-cmd="export">CSV ↓</button></div>'+broadcastControls()+lightingControls()+relocationControls()+raidControls()+S.teams.map((t,i)=>'<div class="team" style="--c:'+colors[i]+'"><b>'+t.name+' · '+t.count+'/7 · '+(t.map==null?'':('LAST MAP '+ADMIN_MAP_NAMES[t.map]))+'</b><small>'+t.members.map(p=>'<span class="member">'+esc(p.name)+(p.cpu?' [CPU]':p.online?'':' [OFF]')+(!S.records[i]&&!(S.phase==='running'&&S.active===i)?' <button data-cmd="remove" data-i="'+i+'" data-slot="'+p.slot+'" title="Remove member">×</button>':'')+'</span>').join(' ')+'</small>'+mapChoice(i)+'<div class="line"><button data-cmd="cpu" data-i="'+i+'" '+(t.count>=7||S.records[i]||S.phase==='running'&&S.active===i?'disabled':'')+'>CPU +</button><button data-cmd="fill" data-i="'+i+'" '+(t.count>=7||S.phase==='running'&&S.active===i||S.records[i]?'disabled':'')+'>FILL 7</button><button data-cmd="start" data-i="'+i+'" '+(t.count===0||S.phase==='running'?'disabled':'')+'>START</button></div></div>').join('')+ranks();$('#raidToggle').onclick=()=>{raidMode=!raidMode;moveMode=false;moveSelection=null;movePointer=null;raidHover=null;op.dataset.key='';updateUI()};op.querySelectorAll('[data-raid]').forEach(b=>b.onclick=()=>{raidDirection=b.dataset.raid;raidMode=true;moveMode=false;moveSelection=null;movePointer=null;raidHover=null;op.dataset.key='';updateUI()});$('#relocateToggle').onclick=()=>{moveMode=!moveMode;raidMode=false;raidHover=null;moveSelection=null;movePointer=null;op.dataset.key='';updateUI()};op.querySelectorAll('[data-lights]').forEach(b=>b.onclick=()=>send({type:'lights',on:b.dataset.lights==='true'}));op.querySelectorAll('[data-broadcast]').forEach(b=>b.onclick=()=>send({type:'broadcast',mode:b.dataset.broadcast}));op.querySelectorAll('[data-follow]').forEach(b=>b.onclick=()=>send({type:'broadcast',mode:'follow',slot:Number(b.dataset.follow)}));op.querySelectorAll('[data-map-team]').forEach(el=>el.onchange=()=>{nextMapChoices[Number(el.dataset.mapTeam)]=el.value});op.querySelectorAll('[data-cmd]').forEach(b=>b.onclick=()=>{if(b.dataset.cmd==='export'){exportRecords();return}if(b.dataset.cmd==='reset'){if(!confirm('모든 참가자와 기록을 초기화합니까?'))return;nextMapChoices.fill('auto')}if(b.dataset.cmd==='remove'&&!confirm('이 참가자를 팀에서 제외합니까?'))return;if(b.dataset.cmd==='lobby'&&S.phase==='running'&&!confirm('진행 중인 팀을 DNF 처리하고 대기 화면으로 이동합니까?'))return;let i=+b.dataset.i;let msg={type:b.dataset.cmd,team:i,slot:b.dataset.slot==null?undefined:+b.dataset.slot};if(b.dataset.cmd==='start')msg.map=nextMapChoices[i]==='auto'?null:Number(nextMapChoices[i]);send(msg)})}}
}
$('#fs').onclick=()=>{if(document.fullscreenElement)document.exitFullscreen?.();else document.documentElement.requestFullscreen?.().catch(()=>{})};
$('#back').onclick=()=>{practice=null;cam=null;uiKey='';clearVictory();clearEffects();release();updateUI()};$('#audio').onclick=()=>{muted=!muted;if(muted){stopPushAudio();stopTeamCallAudio();stopWallBreakAudio();stopRespawnAudio();stopVictoryAudio();stopAmbientAudio();stopPickupAudio();stopSirenAudio();stopOniAudio();stopMonsterAudio();stopDeathAudio();stopHandsAudio();stopFaceAudio()}$('#audio').textContent=muted?'SOUND OFF':'SOUND ON';if(audioCtx){if(muted)audioCtx.suspend();else audioCtx.resume()}else if(!muted)initAudio()};
let ambientBuffer=null,ambientLoading=null,ambientGain=null;
function loadAmbientAudio(){if(!audioCtx)return Promise.resolve(null);if(ambientBuffer)return Promise.resolve(ambientBuffer);if(!ambientLoading)ambientLoading=fetch('/audio/ambient.mp3?v=2259').then(r=>{if(!r.ok)throw Error('ambient');return r.arrayBuffer()}).then(raw=>audioCtx.decodeAudioData(raw)).then(b=>ambientBuffer=b).catch(()=>null);return ambientLoading}
function stopAmbientAudio(){if(ambient){try{ambient.stop()}catch(e){}ambient.disconnect();ambient=null}if(ambientGain){ambientGain.disconnect();ambientGain=null}}
function updateAmbientAudio(active){if(!active||muted||!audioCtx||audioCtx.state!=='running'){stopAmbientAudio();return}if(ambient)return;if(!ambientBuffer){loadAmbientAudio();return}let src=audioCtx.createBufferSource(),gain=audioCtx.createGain();src.buffer=ambientBuffer;src.loop=true;gain.gain.value=.55;src.connect(gain).connect(audioCtx.destination);ambient=src;ambientGain=gain;src.start()}
function initAudio(){if(audioCtx||muted)return;try{audioCtx=new (window.AudioContext||window.webkitAudioContext)();loadAmbientAudio();loadHandsAudio();loadDeathAudio();loadMonsterAudio();loadOniAudio();loadSirenAudio();loadPickupAudio();loadVictoryAudio();loadRespawnAudio();loadWallBreakAudio();loadTeamCallAudio();loadPushAudio()}catch(e){}}
document.addEventListener('pointerdown',()=>{initAudio();if(!muted)audioCtx?.resume()},{once:true});
let monsterBuffer=null,monsterLoading=null,monsterFootBuffer=null,monsterFootLoading=null,monsterSource=null,monsterFootSource=null,monsterVoiceGain=null,monsterFootGain=null,monsterCompressor=null,monsterGain=null,monsterTarget=0,monsterQuietSince=null;
function loadMonsterAudio(){if(!audioCtx)return Promise.resolve(null);if(!monsterBuffer&&!monsterLoading)monsterLoading=fetch('/audio/monster-whisper.mp3?v=2262').then(r=>{if(!r.ok)throw Error('monster voice');return r.arrayBuffer()}).then(raw=>audioCtx.decodeAudioData(raw)).then(b=>monsterBuffer=b).catch(()=>{monsterLoading=null;return null});if(!monsterFootBuffer&&!monsterFootLoading)monsterFootLoading=fetch('/audio/monster-footsteps.mp3?v=2267').then(r=>{if(!r.ok)throw Error('monster footsteps');return r.arrayBuffer()}).then(raw=>audioCtx.decodeAudioData(raw)).then(b=>monsterFootBuffer=b).catch(()=>{monsterFootLoading=null;return null});return Promise.all([monsterBuffer||monsterLoading,monsterFootBuffer||monsterFootLoading])}
function monsterVolume(dist){return Math.pow(Math.max(0,Math.min(1,(8-dist)/7.5)),1.45)}
function stopMonsterAudio(){monsterTarget=0;monsterQuietSince=null;for(let src of [monsterSource,monsterFootSource])if(src){try{src.stop()}catch(e){}src.disconnect()}for(let node of [monsterVoiceGain,monsterFootGain,monsterCompressor,monsterGain])if(node)node.disconnect();monsterSource=monsterFootSource=monsterVoiceGain=monsterFootGain=monsterCompressor=monsterGain=null}
function monsterProximity(dist=Infinity,dead=false){if(!audioCtx||audioCtx.state!=='running'||muted||dead||role!=='player'){stopMonsterAudio();return}let target=monsterVolume(dist),now=audioCtx.currentTime;if(!monsterGain){if(target<=0)return;if(!monsterBuffer&&!monsterFootBuffer){loadMonsterAudio();return}monsterGain=audioCtx.createGain();monsterGain.gain.value=0;monsterCompressor=audioCtx.createDynamicsCompressor();monsterCompressor.threshold.value=-10;monsterCompressor.knee.value=12;monsterCompressor.ratio.value=8;monsterCompressor.attack.value=.003;monsterCompressor.release.value=.09;monsterCompressor.connect(monsterGain).connect(audioCtx.destination);monsterTarget=0}if(target>0){if(!monsterBuffer||!monsterFootBuffer)loadMonsterAudio();if(monsterBuffer&&!monsterSource){let src=audioCtx.createBufferSource(),g=audioCtx.createGain();src.buffer=monsterBuffer;src.loop=true;g.gain.value=1.4;src.connect(g).connect(monsterCompressor);monsterSource=src;monsterVoiceGain=g;src.start()}if(monsterFootBuffer&&!monsterFootSource){let src=audioCtx.createBufferSource(),g=audioCtx.createGain();src.buffer=monsterFootBuffer;src.loop=true;g.gain.value=1.0;src.connect(g).connect(monsterCompressor);monsterFootSource=src;monsterFootGain=g;src.start()}}if(target===0){if(monsterQuietSince===null)monsterQuietSince=now;if(now-monsterQuietSince>=.4){stopMonsterAudio();return}}else monsterQuietSince=null;if(Math.abs(target-monsterTarget)>.0005||target===0&&monsterTarget!==0){monsterGain.gain.setTargetAtTime(target,now,.055);monsterTarget=target}}
const PICKUP_AUDIO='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';let pickupBuffer=null,pickupLoading=null,pickupSource=null,pickupGain=null,pickupGeneration=0;
function loadPickupAudio(){if(!audioCtx)return Promise.resolve(null);if(pickupBuffer)return Promise.resolve(pickupBuffer);if(!pickupLoading){let raw=Uint8Array.from(atob(PICKUP_AUDIO),c=>c.charCodeAt(0));pickupLoading=audioCtx.decodeAudioData(raw.buffer).then(b=>pickupBuffer=b).catch(()=>null)}return pickupLoading}
function stopPickupAudio(){pickupGeneration++;if(pickupSource){try{pickupSource.stop()}catch(e){}pickupSource.disconnect();pickupSource=null}if(pickupGain){pickupGain.disconnect();pickupGain=null}}
function playPickupAudio(){stopPickupAudio();if(muted||!audioCtx)return;let generation=pickupGeneration;loadPickupAudio().then(buffer=>{if(muted||generation!==pickupGeneration)return;if(!buffer){sound('item');return}let src=audioCtx.createBufferSource(),gain=audioCtx.createGain();src.buffer=buffer;src.loop=false;gain.gain.value=.95;src.connect(gain).connect(audioCtx.destination);pickupSource=src;pickupGain=gain;src.start();src.onended=()=>{if(pickupSource===src){src.disconnect();gain.disconnect();pickupSource=null;pickupGain=null}}})}
function sound(kind){if(!audioCtx||muted)return;let d=kind==='impact'?.22:kind==='foot'?.09:kind==='item'?.32:kind==='growl'?1.1:.65, n=Math.floor(audioCtx.sampleRate*d),b=audioCtx.createBuffer(1,n,audioCtx.sampleRate),a=b.getChannelData(0);for(let i=0;i<n;i++)a[i]=(Math.random()*2-1)*Math.exp(-i/n*5);let src=audioCtx.createBufferSource(),f=audioCtx.createBiquadFilter(),g=audioCtx.createGain();src.buffer=b;f.type='bandpass';f.frequency.value=kind==='impact'?180:kind==='foot'?220:kind==='item'?1700:kind==='growl'?95:1100;g.gain.value=kind==='foot'?.12:kind==='item'?.16:kind==='growl'?.18:.32;src.connect(f).connect(g).connect(audioCtx.destination);src.start()}
const face='<svg viewBox="0 0 480 540" xmlns="http://www.w3.org/2000/svg"><defs><radialGradient id="fs" cx=".48" cy=".32" r=".72"><stop stop-color="#b8b9a6"/><stop offset=".36" stop-color="#878c80"/><stop offset=".68" stop-color="#4b514a"/><stop offset="1" stop-color="#0a1010"/></radialGradient><radialGradient id="eye"><stop stop-color="#010203"/><stop offset=".68" stop-color="#090808"/><stop offset=".85" stop-color="#38302c"/><stop offset="1" stop-color="#74776b"/></radialGradient><linearGradient id="hair"><stop stop-color="#030506"/><stop offset=".48" stop-color="#292a25"/><stop offset="1" stop-color="#030405"/></linearGradient><radialGradient id="mouth"><stop stop-color="#000"/><stop offset=".7" stop-color="#110b0c"/><stop offset="1" stop-color="#51413d"/></radialGradient><filter id="rough"><feTurbulence type="fractalNoise" baseFrequency=".045 .12" numOctaves="4" seed="73" result="noise"/><feColorMatrix in="noise" type="saturate" values="0" result="gray"/><feComposite in="gray" in2="SourceGraphic" operator="in" result="grain"/><feBlend in="SourceGraphic" in2="grain" mode="multiply"/></filter><filter id="blur"><feGaussianBlur stdDeviation="5"/></filter></defs><path d="M23 538Q40 367 50 204Q32 15 222 4Q430-10 445 204L475 540 346 477 240 520 104 473Z" fill="url(#hair)"/><path d="M163 361Q177 420 157 472L75 540H400L321 472Q303 428 317 364" fill="#424943" filter="url(#rough)"/><g filter="url(#rough)"><path d="M94 154Q92 58 173 43Q240 14 315 45Q386 73 386 158L375 255Q371 303 343 334L307 370Q286 429 240 464Q193 432 171 370L134 334Q108 301 104 250Z" fill="url(#fs)"/><path d="M101 187Q76 171 84 226Q89 263 112 267L114 227 M374 187Q401 169 394 222Q390 260 367 265L366 227" fill="#545a51"/><path d="M111 147Q154 92 213 156L202 207Q175 231 132 217L112 196Z M269 157Q326 96 369 149L366 198Q342 228 295 217L276 207Z" fill="url(#eye)"/><path d="M118 164Q160 128 204 169M276 169Q321 128 363 161" stroke="#343a34" stroke-width="8" fill="none"/><path d="M127 222Q168 240 205 211M276 211Q317 243 355 220" stroke="#65675b" stroke-width="4" fill="none"/><path d="M226 166Q223 216 204 262L216 277 240 283 264 277 277 262Q257 216 254 167" fill="#62695d"/><path d="M211 269Q222 251 230 272M250 272Q259 252 269 268" stroke="#242a26" stroke-width="8" stroke-linecap="round" fill="none"/><path d="M178 314Q238 276 302 314L307 347Q289 405 240 436Q188 405 174 347Z" fill="url(#mouth)"/><path d="M181 317Q239 292 299 317L293 337Q279 325 268 340L254 325 241 343 227 325 213 339 200 324 187 335Z" fill="#b5b3a0"/><path d="M190 376L207 389 218 378 230 397 241 384 253 398 264 379 276 389 289 375Q271 415 240 428Q208 413 190 376" fill="#858477"/><path d="M129 245Q135 284 170 308M352 246Q345 288 310 308M154 101Q181 111 211 124M326 101Q297 112 269 124M186 349L161 368M296 351L321 367" stroke="#343d36" stroke-width="5" fill="none"/><path d="M131 257L147 270 143 287 164 306M343 257L329 272 332 289 314 305M214 78L221 104 214 123M265 71L258 98 264 123" stroke="#4e5354" stroke-width="2" fill="none"/></g><g stroke="#121717" stroke-linecap="round" fill="none"><path d="M113 44Q49 142 85 304T49 526M153 29Q103 113 106 208T88 453M327 26Q390 90 379 218T406 530M361 44Q426 139 399 316T449 530" stroke-width="12"/><path d="M118 22Q67 142 101 308T67 530M348 28Q402 177 385 300T429 532" stroke="#41423a" stroke-opacity=".5" stroke-width="2"/></g><ellipse cx="240" cy="458" rx="90" ry="36" fill="#000" opacity=".35" filter="url(#blur)"/></svg>';
function handArt(id){return '<svg viewBox="0 0 440 570" xmlns="http://www.w3.org/2000/svg"><defs><linearGradient id="'+id+'s" x1="0" y1=".2" x2="1" y2=".7"><stop stop-color="#1b2221"/><stop offset=".23" stop-color="#656b60"/><stop offset=".48" stop-color="#b1ac98"/><stop offset=".7" stop-color="#777b6f"/><stop offset="1" stop-color="#232a28"/></linearGradient><radialGradient id="'+id+'n"><stop stop-color="#b6b7a5"/><stop offset=".7" stop-color="#7b8274"/><stop offset="1" stop-color="#393f39"/></radialGradient><filter id="'+id+'r"><feTurbulence type="fractalNoise" baseFrequency=".075" numOctaves="4" seed="11" result="n"/><feColorMatrix in="n" type="saturate" values="0" result="g"/><feComposite in="g" in2="SourceGraphic" operator="in" result="c"/><feBlend in="SourceGraphic" in2="c" mode="multiply"/></filter></defs><g filter="url(#'+id+'r)"><path d="M17 570Q45 471 88 411Q102 386 92 351L39 267Q18 236 31 216Q45 199 62 216L115 275 100 225 57 108Q50 82 66 75Q82 65 94 93L144 204 123 53Q120 19 142 16Q164 14 169 47L193 192 207 31Q210 2 230 5Q250 9 248 39L239 202 283 79Q294 48 314 58Q332 66 319 97L283 235 341 173Q363 151 381 166Q395 181 373 205L307 297Q320 352 285 394L222 470 191 570Z" fill="url(#'+id+'s)" stroke="#252b27" stroke-width="3"/><path d="M63 89Q73 81 84 100L95 130Q83 142 70 137L60 108Z M137 30Q147 23 155 40L162 75Q147 84 137 75Z M220 18Q232 12 239 29L237 65Q224 72 214 64Z M300 68Q313 62 318 80L305 111Q291 114 284 104Z M354 172Q369 163 378 177L356 205Q342 203 339 193Z" fill="url(#'+id+'n)" stroke="#51574d" stroke-width="2"/><g stroke="#373f39" fill="none" stroke-linecap="round"><path d="M87 149Q102 144 112 133M105 178L126 170M145 99L171 94M150 119L176 115M212 88L241 90M210 112L240 115M278 133L305 143M269 158L294 168M322 214L345 233" stroke-width="4"/><path d="M113 280Q166 232 206 247Q249 256 268 287M121 309Q168 277 209 291Q249 306 279 287M122 328Q139 367 192 381Q229 380 255 350M161 279Q148 319 173 351M215 305Q208 345 190 368M132 415Q161 438 214 416M119 439Q159 460 209 438" stroke-width="5"/><path d="M104 525Q133 471 140 428T162 360M186 509Q169 458 182 413T228 350M118 394Q145 378 160 353M232 384Q255 348 256 315M176 257L177 219 166 174M233 258L226 218 226 146" stroke="#485658" stroke-width="3"/></g><path d="M17 570L54 475Q92 483 129 510L191 570Z" fill="#161b1a" opacity=".7"/></g></svg>'}
let scareTimer=0,toastTimer=0;
let shoveShakeUntil=0;
let wallBreakBuffer=null,wallBreakLoading=null,wallBreakSource=null,wallBreakGain=null,wallBreakGeneration=0;
function loadWallBreakAudio(){if(!audioCtx)return Promise.resolve(null);if(wallBreakBuffer)return Promise.resolve(wallBreakBuffer);if(!wallBreakLoading)wallBreakLoading=fetch('/audio/wall-break.mp3?v=2263').then(r=>{if(!r.ok)throw Error('wall break audio');return r.arrayBuffer()}).then(raw=>audioCtx.decodeAudioData(raw)).then(b=>wallBreakBuffer=b).catch(()=>{wallBreakLoading=null;return null});return wallBreakLoading}
function stopWallBreakAudio(){wallBreakGeneration++;if(wallBreakSource){try{wallBreakSource.stop()}catch(e){}wallBreakSource.disconnect();wallBreakSource=null}if(wallBreakGain){wallBreakGain.disconnect();wallBreakGain=null}}
function playWallBreakAudio(){stopWallBreakAudio();if(!audioCtx||muted)return;let id=wallBreakGeneration;loadWallBreakAudio().then(buffer=>{if(muted||id!==wallBreakGeneration||audioCtx.state!=='running')return;if(!buffer){sound('item');return}let src=audioCtx.createBufferSource(),gain=audioCtx.createGain();src.buffer=buffer;src.loop=false;gain.gain.value=.8;src.connect(gain).connect(audioCtx.destination);wallBreakSource=src;wallBreakGain=gain;src.onended=()=>{if(wallBreakSource===src){src.disconnect();gain.disconnect();wallBreakSource=null;wallBreakGain=null}};src.start()})}
let pushAudioBuffer=null,pushAudioLoading=null,pushAudioGeneration=0,pushAudioSources=new Set();
function loadPushAudio(){if(!audioCtx)return Promise.resolve(null);if(pushAudioBuffer)return Promise.resolve(pushAudioBuffer);if(!pushAudioLoading)pushAudioLoading=fetch('/audio/push.mp3?v=2265').then(r=>{if(!r.ok)throw Error('push audio');return r.arrayBuffer()}).then(raw=>audioCtx.decodeAudioData(raw)).then(b=>pushAudioBuffer=b).catch(()=>{pushAudioLoading=null;return null});return pushAudioLoading}
function stopPushAudio(){pushAudioGeneration++;for(let q of pushAudioSources){try{q.src.stop()}catch(e){}q.src.disconnect();q.gain.disconnect()}pushAudioSources.clear()}
function playPushAudio(){if(!audioCtx||muted)return;let id=pushAudioGeneration;loadPushAudio().then(buffer=>{if(muted||id!==pushAudioGeneration||audioCtx.state!=='running')return;if(!buffer){sound('impact');return}let src=audioCtx.createBufferSource(),gain=audioCtx.createGain();src.buffer=buffer;src.loop=false;gain.gain.value=.85;src.connect(gain).connect(audioCtx.destination);let q={src,gain};pushAudioSources.add(q);src.onended=()=>{if(pushAudioSources.delete(q)){src.disconnect();gain.disconnect()}};src.start()})}
function reward(k,silent=false){if(!silent){if(k==='broken')playWallBreakAudio();else if(k==='pushed'||k==='push_sent')playPushAudio();else if(!['light','speed','armor','sent','overview','breaker'].includes(k))sound('item');}if(k==='pushed')shoveShakeUntil=performance.now()+320;let n=$('#reward'),labels={relocated:['↠','MOVED BY OPERATOR','운영자가 위치를 변경했습니다'],push_sent:['↠','TEAMMATE PUSHED','괴물 쪽으로 팀원을 밀었습니다'],pushed:['!','YOU WERE PUSHED','팀원에게 밀렸습니다'],breaker:['⛏','WALL BREAKER','벽 앞에서 BREAK · 벽 1칸 파괴'],broken:['✓','WALL BROKEN','새로운 통로가 열렸습니다'],overview:['✦','RARE · MAP REVEAL','전체 미로 공개 · 5초'],light:['✦','LIGHT BOOST','탐색 시야 범위 확대 · 15초'],speed:['ϟ','SPEED BOOST','이동 속도 증가 · 10초'],armor:['⛨','PROTECTION','괴물 공격 방어 · 20초'],sent:['✓','PRANK SENT','팀원에게 공포 효과 전달'],shield:['⛨','SHIELD BLOCKED','보호막으로 공격 방어']},v=labels[k];n.innerHTML='<b>'+v[0]+' '+v[1]+'</b><small>'+v[2]+'</small>';n.classList.remove('hidden');clearTimeout(toastTimer);toastTimer=setTimeout(()=>n.classList.add('hidden'),2400)}
const ENEMY_NAMES={oni:'푸른 돌진 괴물',doctor:'의사 좀비',worker:'감염된 인부',suit:'호텔 고스트',spirit:'영안실 유령',mutant:'변이 실험체'};
function deathPortrait(kind){
 if(kind==='oni'){let c=document.createElement('canvas');c.width=c.height=360;let x=c.getContext('2d');x.translate(180,180);x.scale(3.4,3.4);oniArt(x,0);return '<img src="'+c.toDataURL()+'" alt="ONI">'}
 let c=document.createElement('canvas');c.width=360;c.height=360;let x=c.getContext('2d');let p={doctor:['#a2aa91','#d5d6c8','#87998d'],worker:['#77854e','#d9a435','#a8652d'],suit:['#a1c8d0','#303747','#d6d5c6'],spirit:['#526878','#dae5e5','#a4c4d0'],mutant:['#9a777e','#66545b','#91b34a']}[kind];
 if(!p)return face;
 x.imageSmoothingEnabled=false;let r=rnd(937);function b(a,y,w,h,color){x.fillStyle=color;x.fillRect(a*10,y*10,w*10,h*10)}
 b(4,21,28,14,p[1]);b(8,3,20,22,p[0]);b(8,3,20,3,p[2]);b(8,4,2,19,'#293332');b(26,4,2,19,'#26322f');
 for(let i=0;i<38;i++){let a=10+Math.floor(r()*16),y=5+Math.floor(r()*17);b(a,y,1,1,i%2?p[2]:p[0])}
 b(10,9,6,5,'#10191b');b(20,9,6,5,'#10191b');b(12,10,2,2,kind==='spirit'?'#c9ffff':'#cad2a1');b(22,10,2,2,kind==='spirit'?'#c9ffff':'#cad2a1');b(15,17,6,5,'#1c1516');
 if(kind==='doctor'){b(7,1,22,5,p[1]);b(9,16,18,7,p[2]);b(17,19,5,3,'#7b3530');b(16,25,4,11,'#536f62')}
 if(kind==='worker'){b(5,3,26,4,p[1]);b(9,0,18,4,p[1]);b(15,0,6,2,'#f2d16e');b(3,27,30,2,'#d2d8b6')}
 if(kind==='suit'){b(8,1,20,5,'#252c39');b(15,24,6,12,p[2]);b(17,25,2,9,'#8c393c')}
 if(kind==='spirit'){b(5,1,26,4,p[1]);b(5,4,5,22,p[1]);b(26,4,5,22,p[1]);b(10,6,16,17,'#17232d');b(12,10,4,3,'#ceffff');b(20,10,4,3,'#ceffff')}
 if(kind==='mutant'){b(22,5,7,14,'#3d5058');b(23,10,4,4,'#b8e576');b(10,18,5,3,'#673b39');b(24,25,6,7,'#91b34a')}
 return '<img alt="" style="width:min(90vw,540px);height:auto;image-rendering:pixelated" src="'+c.toDataURL()+'">';
}
const FACE_TRAP_AUDIO='data:audio/ogg;base64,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';let faceAudio=null,faceAudioTimer=0;
function stopFaceAudio(){clearTimeout(faceAudioTimer);if(faceAudio){faceAudio.pause();faceAudio.currentTime=0;faceAudio=null}}
function playFaceAudio(){if(muted)return;stopFaceAudio();let a=new Audio(FACE_TRAP_AUDIO);faceAudio=a;a.volume=.8;a.play().catch(()=>{if(faceAudio===a)stopFaceAudio()});faceAudioTimer=setTimeout(stopFaceAudio,1100)}
const HANDS_TRAP_AUDIO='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';let handsBuffer=null,handsSource=null,handsGeneration=0,handsLoading=null;
function loadHandsAudio(){if(!audioCtx)return Promise.resolve(null);if(handsBuffer)return Promise.resolve(handsBuffer);if(!handsLoading){let raw=Uint8Array.from(atob(HANDS_TRAP_AUDIO),c=>c.charCodeAt(0));handsLoading=audioCtx.decodeAudioData(raw.buffer).then(b=>handsBuffer=b).catch(()=>null)}return handsLoading}
function stopHandsAudio(){handsGeneration++;if(handsSource){try{handsSource.stop()}catch(e){}handsSource=null}}
function playHandsAudio(){stopHandsAudio();if(muted||!audioCtx)return;let id=handsGeneration,start=audioCtx.currentTime+.276,limit=audioCtx.currentTime+2.3;loadHandsAudio().then(buffer=>{if(!buffer||muted||id!==handsGeneration)return;let now=audioCtx.currentTime;if(now>=limit)return;let src=audioCtx.createBufferSource(),gain=audioCtx.createGain();src.buffer=buffer;gain.gain.value=.8;src.connect(gain).connect(audioCtx.destination);handsSource=src;let at=Math.max(now,start);src.start(at,0,Math.min(buffer.duration,limit-at));src.onended=()=>{if(handsSource===src)handsSource=null}})}
const DEATH_AUDIO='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';let deathBuffer=null,deathSource=null,deathGeneration=0,deathLoading=null;
function loadDeathAudio(){if(!audioCtx)return Promise.resolve(null);if(deathBuffer)return Promise.resolve(deathBuffer);if(!deathLoading){let raw=Uint8Array.from(atob(DEATH_AUDIO),c=>c.charCodeAt(0));deathLoading=audioCtx.decodeAudioData(raw.buffer).then(b=>deathBuffer=b).catch(()=>null)}return deathLoading}
function stopDeathAudio(){deathGeneration++;if(deathSource){try{deathSource.stop()}catch(e){}deathSource=null}}
function playDeathAudio(){stopDeathAudio();if(muted||!audioCtx)return;let id=deathGeneration,limit=audioCtx.currentTime+3;loadDeathAudio().then(buffer=>{if(muted||id!==deathGeneration||audioCtx.currentTime>=limit)return;if(!buffer){sound('scare');return}let src=audioCtx.createBufferSource(),gain=audioCtx.createGain();src.buffer=buffer;gain.gain.value=.8;src.connect(gain).connect(audioCtx.destination);deathSource=src;src.start(0,0,Math.min(buffer.duration,limit-audioCtx.currentTime));src.onended=()=>{if(deathSource===src)deathSource=null}})}
let respawnBuffer=null,respawnLoading=null,respawnSource=null,respawnGain=null,respawnGeneration=0;
function loadRespawnAudio(){if(!audioCtx)return Promise.resolve(null);if(respawnBuffer)return Promise.resolve(respawnBuffer);if(!respawnLoading)respawnLoading=fetch('/audio/respawn.mp3?v=2261').then(r=>{if(!r.ok)throw Error('respawn');return r.arrayBuffer()}).then(raw=>audioCtx.decodeAudioData(raw)).then(b=>respawnBuffer=b).catch(()=>{respawnLoading=null;return null});return respawnLoading}
function stopRespawnAudio(){respawnGeneration++;if(respawnSource){try{respawnSource.stop()}catch(e){}respawnSource.disconnect();respawnSource=null}if(respawnGain){respawnGain.disconnect();respawnGain=null}}
function playRespawnAudio(){stopRespawnAudio();if(!audioCtx||muted)return;let id=respawnGeneration,end=audioCtx.currentTime+1;loadRespawnAudio().then(buffer=>{if(!buffer||muted||id!==respawnGeneration||audioCtx.currentTime>=end)return;let src=audioCtx.createBufferSource(),gain=audioCtx.createGain();src.buffer=buffer;src.loop=false;gain.gain.value=.8;src.connect(gain).connect(audioCtx.destination);respawnSource=src;respawnGain=gain;src.start(0,0,Math.min(buffer.duration,end-audioCtx.currentTime));src.onended=()=>{if(respawnSource===src){src.disconnect();gain.disconnect();respawnSource=null;respawnGain=null}}})}
function scare(k,silent=false){if(typeof k==='string'&&k.startsWith('caught'))stopMonsterAudio();if(k==='respawn'){stopDeathAudio();clearTimeout(scareTimer);$('#scare').classList.add('hidden');$('#scare').innerHTML='';if(practice)practice.me.respawnAt=performance.now();if(!silent)playRespawnAudio();return}if(typeof k!=='string')return;if(['light','speed','armor','sent','shield','item','overview','breaker','broken','push_sent','pushed','relocated'].includes(k)){reward(k==='item'?'light':k,silent);return}stopRespawnAudio();stopDeathAudio();stopHandsAudio();stopFaceAudio();let e=$('#scare');clearTimeout(scareTimer);e.classList.remove('handsMode','faceMode','deathMode');if(k==='caught'||k.startsWith('caught_')){e.classList.add('deathMode');let kind=k.split('_')[1];e.innerHTML='<div class="deathGhost">'+deathPortrait(kind)+'</div><div class="deathText"><b>YOU DIED</b><small>'+(ENEMY_NAMES[kind]||'괴물')+'에게 잡혔습니다 · 3초 후 부활</small></div>';e.classList.remove('hidden');if(!silent)playDeathAudio();scareTimer=setTimeout(()=>{stopDeathAudio();e.classList.add('hidden');e.innerHTML=''},3000);return}if(!['prank','hands','hand'].includes(k))return;let both=k==='hands'||k==='hand';e.classList.add(both?'handsMode':'faceMode');e.innerHTML=both?'<div class="hand leftHand">'+handArt('lh')+'</div><div class="hand rightHand">'+handArt('rh')+'</div>':face;e.classList.remove('hidden');if(!silent){if(both)playHandsAudio();else playFaceAudio()}scareTimer=setTimeout(()=>{stopHandsAudio();stopFaceAudio();e.classList.add('hidden');e.innerHTML=''},both?2300:1100)}
function input(){let x=(keys.ArrowRight||keys.d?1:0)-(keys.ArrowLeft||keys.a?1:0),y=(keys.ArrowDown||keys.s?1:0)-(keys.ArrowUp||keys.w?1:0);return x||y?[x,y]:[dx,dy]}
addEventListener('keydown',e=>{if(['INPUT','SELECT','TEXTAREA','BUTTON'].includes(e.target?.tagName)||(!practice&&!(role==='player'&&S.phase==='running'&&S.me?.team===S.active&&!(S.countdown>0))))return;keys[e.key]=true;if(e.key.startsWith('Arrow'))e.preventDefault()});addEventListener('keyup',e=>keys[e.key]=false);addEventListener('blur',()=>{keys={};dx=dy=0});
let pointer=null;function stickMove(e){let r=stick.getBoundingClientRect(),x=e.clientX-r.left-r.width/2,y=e.clientY-r.top-r.height/2,d=Math.max(1,Math.hypot(x,y)/43);dx=x/d/43;dy=y/d/43;knob.style.transform='translate('+dx*43+'px,'+dy*43+'px)'}
stick.onpointerdown=e=>{pointer=e.pointerId;stick.setPointerCapture(pointer);stickMove(e)};stick.onpointermove=e=>{if(pointer===e.pointerId)stickMove(e)};function release(){pointer=null;dx=dy=0;knob.style.transform=''}stick.onpointerup=stick.onpointercancel=stick.onlostpointercapture=release;
setInterval(()=>{let [x,y]=input();if(!practice&&S.me&&S.phase==='running'&&S.me.team===S.active&&!(S.countdown>0))send({type:'move',x,y})},50);
let practiceLoading=false;
async function startPractice(){if(practiceLoading)return;practiceLoading=true;try{let selectedMap=$('#practiceMap');if(selectedMap)practiceMap=Number(selectedMap.value);if(!Number.isInteger(practiceMap)||practiceMap<0||practiceMap>4)practiceMap=0;let wanted=practiceMap;let world=await fetch('/practice?map='+wanted,{cache:'no-store'}).then(r=>{if(!r.ok)throw Error('practice');return r.json()});if(world.theme!==['WARD 09','SUBLEVEL 4','ASHEN HOTEL','THE MORGUE','BLACKSITE'][wanted])throw Error('Training map mismatch');if(S.phase==='running'&&S.me?.team===S.active)return;clearVictory();clearEffects();release();keys={};mapKey='';mapCache=null;revealWorld=null;let [x,y]=world.starts[0];practice={world,me:{x,y,angle:0,light:0,boost:0,shield:0,overview:0,blocks:0,breaking:null,sprint:0,sprint_cd:0,threat:false,call_cd:0,push_cd:0,pushed:0,deaths:0,dead:0,immune:0},ally:null,mobs:[],itemQueue:[],start:performance.now(),spawn:0,calls:[],nextCall:performance.now()+20000,callIndex:0};cam=null;practiceAlly(0,0);updateUI()}catch(e){notice.textContent='Practice unavailable'}finally{practiceLoading=false}}
function valid(g,x,y){return [-.19,.19].every(a=>[-.19,.19].every(b=>g[Math.floor(y+b)]?.[Math.floor(x+a)]===0))}
function practiceCalls(now,dt){let a=practice;if(!a)return;let p=a.me;p.call_cd=Math.max(0,(p.call_cd||0)-dt);a.calls=a.calls.filter(c=>c.until>now);if(now<a.nextCall||p.dead)return;a.nextCall=now+20000;let cells=[];a.world.grid.forEach((row,y)=>row.forEach((v,x)=>{let d=Math.hypot(x+.5-p.x,y+.5-p.y);if(!v&&d>=3&&d<=11)cells.push([x+.5,y+.5])}));if(!cells.length)return;let [x,y]=cells[Math.floor(Math.random()*cells.length)];a.calls.push({id:'practice-'+(++a.callIndex),name:'CPU '+(2+(a.callIndex-1)%6),x,y,until:now+3000});playTeamCallAudio()}
let practiceFields=new WeakMap();
function practiceDistances(g,tx,ty){let cache=practiceFields.get(g);if(!cache){cache=new Map();practiceFields.set(g,cache)}let key=tx+','+ty;if(cache.has(key))return cache.get(key);let q=[[tx,ty]],dist=new Map([[tx+','+ty,0]]);for(let n=0;n<q.length;n++){let [a,b]=q[n];for(let [u,v] of [[1,0],[-1,0],[0,1],[0,-1]]){let i=a+u,j=b+v,k=i+','+j;if(g[j]?.[i]===0&&!dist.has(k)){dist.set(k,dist.get(a+','+b)+1);q.push([i,j])}}}cache.set(key,dist);if(cache.size>48)cache.delete(cache.keys().next().value);return dist}
function monsterSees(g,a,b,limit=8){let dx=b.x-a.x,dy=b.y-a.y,d=Math.hypot(dx,dy);return d<=limit&&(d<1e-9||rayStop(g,a.x,a.y,dx/d,dy/d,d)>=d-1e-8)}
function practicePushTarget(){return practice?{name:'NO COOLDOWN'}:null}
function practicePush(){
 let a=practice;if(!a||a.me.dead)return;let p=a.me,g=a.world.grid,q=a.ally;
 // Training-only: recall the dummy if dead, far away or blocked by a wall.
 let reachable=q&&!q.dead&&monsterSees(g,p,q,1.65);
 if(!reachable){a.ally=null;practiceAlly(0,0);q=a.ally}
 if(!q)return;
 let candidates=a.mobs.filter(m=>!(m.stun>0)&&monsterSees(g,q,m,8)&&Math.hypot(m.x-q.x,m.y-q.y)>.52).sort((x,y)=>Math.hypot(x.x-q.x,x.y-q.y)-Math.hypot(y.x-q.x,y.y-q.y));
 let directions=candidates.map(m=>({dx:m.x-q.x,dy:m.y-q.y,length:Math.min(4,Math.hypot(m.x-q.x,m.y-q.y)-.28),m}));
 directions.push({dx:q.x-p.x,dy:q.y-p.y,length:4,m:null},...[[1,0],[-1,0],[0,1],[0,-1]].map(([dx,dy])=>({dx,dy,length:4,m:null})));
 let best=null;
 for(let v of directions){let d=Math.hypot(v.dx,v.dy);if(d<.001)continue;let dx=v.dx/d,dy=v.dy/d,len=0;for(let step=.06;step<=v.length+.001;step+=.06){if(!valid(g,q.x+dx*step,q.y+dy*step))break;len=step}if(len<.15)continue;let candidate={dx,dy,left:len,m:v.m};if(v.m||len>=1){best=candidate;break}if(!best||len>best.left)best=candidate}
 if(!best){a.ally=null;practiceAlly(0,0);q=a.ally;if(!q)return;let dx=q.x-p.x,dy=q.y-p.y,d=Math.hypot(dx,dy)||1;best={dx:dx/d,dy:dy/d,left:4,m:null}}
 p.push_cd=0;p.shove=.36;p.angle=Math.atan2(q.y-p.y,q.x-p.x);q.pushed=1;q.guard=0;q.angle=Math.atan2(best.dy,best.dx);q.knock={dx:best.dx,dy:best.dy,left:best.left};if(best.m)best.m.forced=2.5;scare('push_sent');updatePushButton()
}
function practiceKnock(a,q,dt){let k=q.knock;if(!k)return;let left=Math.min(k.left,10*dt);while(left>1e-6){let step=Math.min(.06,left),x=q.x+k.dx*step,y=q.y+k.dy*step;if(!valid(a.world.grid,x,y)){q.knock=null;return}q.x=x;q.y=y;k.left-=step;left-=step;let m=a.mobs.find(m=>!(m.stun>0)&&Math.hypot(m.x-q.x,m.y-q.y)<.52);if(m){q.dead=3;q.knock=null;m.stun=1.5;m.forced=0;m.chase=0;m.speed=0;sound('impact');return}}if(k.left<=1e-6)q.knock=null}
function practiceAlly(dt,elapsed){let a=practice,p=a.me,g=a.world.grid;if(!a.ally){let choices=[[1,0],[-1,0],[0,1],[0,-1]].map(([x,y])=>[Math.floor(p.x)+x+.5,Math.floor(p.y)+y+.5]).filter(([x,y])=>valid(g,x,y));if(!choices.length)return;let [x,y]=choices[0];a.ally={x,y,name:'CPU ALLY',angle:0,dead:0,guard:0,pushed:0,moving:false};return}let q=a.ally;q.guard=Math.max(0,q.guard-elapsed);q.pushed=Math.max(0,q.pushed-elapsed);if(q.dead>0){q.dead=Math.max(0,q.dead-elapsed);if(!q.dead)a.ally=null;return}q.moving=false;if(q.knock){practiceKnock(a,q,dt);return}if(q.pushed||Math.hypot(p.x-q.x,p.y-q.y)<1.15)return;let tx=Math.floor(p.x),ty=Math.floor(p.y),cx=Math.floor(q.x),cy=Math.floor(q.y),field=practiceDistances(g,tx,ty),opts=[[cx+1,cy],[cx-1,cy],[cx,cy+1],[cx,cy-1]].filter(v=>field.has(v.join(','))).sort((u,v)=>field.get(u.join(','))-field.get(v.join(',')));let goal=cx===tx&&cy===ty?[p.x,p.y]:opts[0]?.map(v=>v+.5);if(!goal)return;if((cx!==tx||cy!==ty)&&q.way!==cx+','+cy&&Math.hypot(cx+.5-q.x,cy+.5-q.y)>.09)goal=[cx+.5,cy+.5];else q.way=cx+','+cy;let dx=goal[0]-q.x,dy=goal[1]-q.y,d=Math.hypot(dx,dy);if(d<.02)return;let step=Math.min(d,dt*2.8);if(valid(g,q.x+dx/d*step,q.y))q.x+=dx/d*step;if(valid(g,q.x,q.y+dy/d*step))q.y+=dy/d*step;q.angle=Math.atan2(dy,dx);q.moving=true}
function rollPracticeItem(){let good=Math.random()<.51,types=good?[0,1,2,6,7]:[4,5],weights=good?[6,4,5,1,2]:[1,1];let r=Math.random()*weights.reduce((a,b)=>a+b,0);for(let i=0;i<weights.length;i++){r-=weights[i];if(r<0)return types[i]}return types.at(-1)}
function practiceRespawnItems(a,now){let queue=a.itemQueue;if(!queue?.length||queue[0].due>now)return;let w=a.world,g=w.grid,occupied=new Set(w.items.map(it=>it.x+','+it.y)),living=[a.me,a.ally].filter(p=>p&&!p.dead),pool=[];g.forEach((row,y)=>row.forEach((v,x)=>{let q={x:x+.5,y:y+.5};if(!v&&!occupied.has(q.x+','+q.y)&&(q.x!==w.exit[0]||q.y!==w.exit[1])&&living.every(p=>Math.hypot(q.x-p.x,q.y-p.y)>=2.5&&!monsterSees(g,p,q,sightRadius(p))))pool.push(q)}));let pending=[];for(let it of queue){if(it.due>now||w.items.length>=32){pending.push(it);continue}let eligible=pool.filter(q=>Math.hypot(q.x-it.x,q.y-it.y)>=2);if(!eligible.length){pending.push({...it,due:now+1000});continue}let q=eligible[Math.floor(Math.random()*eligible.length)];pool.splice(pool.indexOf(q),1);w.items.push({...q,kind:rollPracticeItem()})}a.itemQueue=pending.sort((a,b)=>a.due-b.due)}
function practiceTrap(a,kind){if(kind!==4&&kind!==5)return;let effect=kind===4?'prank':'hands';if(a.ally&&!a.ally.dead&&Math.random()<.5){a.ally.trapEffect=effect;a.ally.trapUntil=performance.now()+(kind===4?1100:2300);reward('sent')}else scare(effect)}
function practiceStep(dt,elapsed=dt){let p=practice.me,w=practice.world;practiceRespawnItems(practice,performance.now());practiceCalls(performance.now(),elapsed);p.shove=Math.max(0,(p.shove||0)-elapsed);p.push_cd=Math.max(0,(p.push_cd||0)-elapsed);p.sprint=Math.max(0,(p.sprint||0)-elapsed);p.sprint_cd=Math.max(0,(p.sprint_cd||0)-elapsed);for(let k of ['boost','light','shield','overview'])p[k]=Math.max(0,(p[k]||0)-elapsed);if(p.dead>0){p.dead=Math.max(0,p.dead-elapsed);if(p.dead===0){[p.x,p.y]=w.starts[0];p.immune=3;scare('respawn')}return}p.immune=Math.max(0,(p.immune||0)-elapsed);if(p.breaking){let b=p.breaking;b.remaining-=elapsed;if(b.remaining<=0){if(w.grid[b.y][b.x]===1){w.grid[b.y][b.x]=0;practiceFields.delete(w.grid);gridSignatures.delete(w.grid);p.blocks--;scare('broken')}p.breaking=null}}let [x,y]=p.breaking||p.shove>0?[0,0]:input(),d=Math.max(1,Math.hypot(x,y)),speed=Math.max(3*(p.boost>0?1.45:1),p.sprint>0?5.2:0);if(valid(w.grid,p.x+x/d*speed*dt,p.y))p.x+=x/d*speed*dt;if(valid(w.grid,p.x,p.y+y/d*speed*dt))p.y+=y/d*speed*dt;if(x||y)p.angle=Math.atan2(y,x);for(let i=w.items.length-1;i>=0;i--){let it=w.items[i];if(Math.hypot(p.x-it.x,p.y-it.y)<.45){if([4,5].includes(it.kind)&&performance.now()-practice.start<5000)continue;w.items.splice(i,1);playPickupAudio();(practice.itemQueue??=[]).push({due:performance.now()+5000,x:it.x,y:it.y});practice.itemQueue.sort((a,b)=>a.due-b.due);if(it.kind<3){p[['light','boost','shield'][it.kind]]=[15,10,20][it.kind];scare(['light','speed','armor'][it.kind])}else if(it.kind===6){p.overview=5;scare('overview')}else if(it.kind===7){p.blocks++;scare('breaker')}else practiceTrap(practice,it.kind)}}if(Math.hypot(p.x-w.exit[0],p.y-w.exit[1])<.45){let seconds=(performance.now()-practice.start)/1000;notice.textContent='TRAINING COMPLETE · '+fmt(seconds);practice=null;uiKey='';celebrateEscape('',seconds,true);updateUI();return}
 practiceAlly(dt,elapsed);practice.spawn+=dt;if(practice.spawn>8&&practice.mobs.length<3){let cells=[];w.grid.forEach((row,j)=>row.forEach((v,i)=>{if(!v&&Math.hypot(p.x-i-.5,p.y-j-.5)>4&&Math.hypot(p.x-i-.5,p.y-j-.5)<8&&practice.mobs.every(m=>Math.hypot(m.x-i-.5,m.y-j-.5)>2))cells.push([i+.5,j+.5])}));if(cells.length){let [x,y]=cells[Math.floor(Math.random()*cells.length)];practice.mobs.push({x,y,kind:({ 'WARD 09':'doctor','SUBLEVEL 4':'worker','ASHEN HOTEL':'suit','THE MORGUE':'spirit','BLACKSITE':'mutant'})[w.theme]||'doctor',angle:0,chase:0,speed:1.55,trail:[],mark:0});practice.spawn=0}}
 p.threat=false;for(let m of practice.mobs){if(m.stun>0){m.stun=Math.max(0,m.stun-elapsed);if(m.stun>0)continue}m.forced=Math.max(0,(m.forced||0)-elapsed);let ally=practice.ally,seen=monsterSees(w.grid,m,p),goal;if(seen){p.threat=true;m.lost=0;m.lastSeen=[p.x,p.y];m.patrol=null;m.chase=Math.min(20,m.chase+dt);m.speed=Math.min(4.15,1.55+m.chase*.17);goal=m.lastSeen}else if(m.lastSeen&&(m.lost=(m.lost||0)+elapsed)<10){p.threat=true;goal=m.lastSeen;m.speed=Math.min(2.8,1.55+m.chase*.17)}else{if(m.lastSeen)m.way=null;m.lastSeen=null;m.chase=0;m.speed=1.55;if(!m.patrol||Math.hypot(m.x-m.patrol[0],m.y-m.patrol[1])<.25){let field=practiceDistances(w.grid,Math.floor(m.x),Math.floor(m.y)),pool=[...field].filter(([k,v])=>v>=4&&v<=10).map(([k])=>k.split(',').map(v=>Number(v)+.5));m.patrol=pool.length?pool[Math.floor(Math.random()*pool.length)]:[m.x,m.y]}goal=m.patrol}if(m.forced&&ally&&!ally.dead&&monsterSees(w.grid,m,ally)){goal=[ally.x,ally.y];m.lastSeen=goal}m.mark+=dt;if(m.mark>.27){m.trail.push([m.x,m.y]);if(m.trail.length>20)m.trail.shift();m.mark=0}let tx=Math.floor(goal[0]),ty=Math.floor(goal[1]),dist=practiceDistances(w.grid,tx,ty);let a=Math.floor(m.x),b=Math.floor(m.y),opts=[[a+1,b],[a-1,b],[a,b+1],[a,b-1]].filter(([i,j])=>dist.has(i+','+j)).sort((u,v)=>dist.get(u.join(','))-dist.get(v.join(',')));if(opts.length){let [i,j]=opts[0],cx=a+.5,cy=b+.5,cell=a+','+b;let xx=i+.5-m.x,yy=j+.5-m.y;if(a===tx&&b===ty){xx=goal[0]-m.x;yy=goal[1]-m.y}else if(m.way!==cell&&Math.hypot(cx-m.x,cy-m.y)>.09){xx=cx-m.x;yy=cy-m.y}else{m.way=cell}let l=Math.max(.01,Math.hypot(xx,yy)),step=Math.min(l,dt*m.speed);if(valid(w.grid,m.x+xx/l*step,m.y))m.x+=xx/l*step;if(valid(w.grid,m.x,m.y+yy/l*step))m.y+=yy/l*step;m.angle=Math.atan2(yy,xx)}if(ally&&!ally.dead&&Math.hypot(m.x-ally.x,m.y-ally.y)<.52){ally.dead=3;ally.knock=null;m.forced=0;m.chase=0;m.speed=1.55;if(ally.pushed>0){m.stun=1.5;m.speed=0;sound('impact')}continue}if(Math.hypot(m.x-p.x,m.y-p.y)<.5&&!p.immune){if(p.shield>0){p.shield=0;p.immune=3;scare('shield')}else{p.dead=3;p.breaking=null;p.sprint=0;p.threat=false;p.boost=p.light=p.shield=p.overview=0;p.deaths++;scare('caught_'+m.kind)}practice.mobs=[];practice.spawn=0;break}}
}
function resize(){let d=Math.min(devicePixelRatio||1,role==='player'?1.25:1.5);W=innerWidth;H=innerHeight;C.width=W*d;C.height=H*d;ctx.setTransform(d,0,0,d,0,0)}addEventListener('resize',resize);resize();
function rnd(seed){return ()=>{seed=(seed*1664525+1013904223)>>>0;return seed/4294967296}}
function ellipse(x,y,rx,ry,fill){ctx.fillStyle=fill;ctx.beginPath();ctx.ellipse(x,y,rx,ry,0,0,Math.PI*2);ctx.fill()}
function limb(x,y,x2,y2,w,col){ctx.strokeStyle=col;ctx.lineWidth=w;ctx.lineCap='round';ctx.beginPath();ctx.moveTo(x,y);ctx.lineTo(x2,y2);ctx.stroke()}
// Original voxel models, projected directly into the existing top-down world.
const VOX={
 oni:['#414a99','#777fca','#272d67','#151839'],oniDark:['#30285f','#555295','#191638','#100c24'],oniMouth:['#100b1a','#2d1836','#07050f','#030309'],oniTeeth:['#d3cdb2','#f6eedb','#a6a29b','#6c6574'],
 skin:['#bb9e82','#d1b69a','#9b7d66','#755d4b'],hair:['#342d28','#4a4035','#211e1b','#171614'],
 jacket:['#526c70','#6d8987','#394e54','#263a41'],pants:['#344654','#495c6e','#263540','#19252e'],
 boot:['#242a2a','#424a46','#151a1a','#101415'],pack:['#515c42','#727d58','#383f30','#272d24'],
 zombie:['#69794b','#899562','#46583a','#303d29'],rot:['#59634b','#778067','#384536','#252f26'],
 torn:['#52645b','#68796b','#354a42','#263730'],zlegs:['#454954','#5e6370','#2e3440','#242831'],
 coat:['#c3c7bd','#e8e7d9','#8c9991','#65766c'],scrubs:['#496d65','#6d9282','#314b46','#253b37'],
 mask:['#bbc9bb','#e5e9d7','#8b9e91','#596f66'],helmet:['#d4a037','#ffdf76','#a36c22','#65491e'],
 vest:['#bf792d','#e9ac47','#975022','#693819'],reflect:['#c5c7a3','#f2eec1','#939f91','#6d786b'],
 suit:['#323841','#535964','#22262f','#141922'],shirt:['#d3d1bd','#f0e8d4','#999d9a','#737b7c'],tie:['#743039','#a34a4c','#4d1d27','#31151c'],
 ghost:['#8bb8c9','#c4f0ed','#5f849b','#466475'],shroud:['#c0d4d7','#e9f6ef','#8faeb8','#678692'],ghair:['#202f3d','#3f5260','#121f2d','#101722'],
 mutant:['#74646b','#a68b8a','#4f414e','#332a39'],mutcloth:['#a69a73','#c9b88c','#6f6853','#4c493d'],metal:['#53616c','#8699a3','#36434c','#1d2934'],toxin:['#749747','#c7ec80','#496a36','#344a28'],
 blood:['#682c25','#943c32','#4e201d','#331716'],lamp:['#b4ac83','#eee7b4','#827b5a','#49452f']
};
function humanModel(p,t,scale,monster=false,ctx,now=performance.now()){
 ctx.save();ctx.translate(p.x*t,p.y*t);ctx.scale(t/39,t/39);
 let angle=(p.angle||0)+Math.PI/2,co=Math.cos(angle),si=Math.sin(angle),faces=[],part=0,kind=p.kind||'doctor';
 ctx.fillStyle=monster&&['suit','spirit'].includes(kind)?'#81bfc324':'#0009';ctx.beginPath();ctx.ellipse(2,4,monster?20:13,monster?21:13,0,0,Math.PI*2);ctx.fill();
 function world(v){return [v[0]*co-v[1]*si,v[0]*si+v[1]*co,v[2]]}
 function project(v){return [v[0]-.22*v[2],v[1]-.52*v[2]]}
 function poly(v,color){ctx.fillStyle=color;ctx.beginPath();for(let i=0;i<v.length;i++){let q=project(v[i]);i?ctx.lineTo(q[0],q[1]):ctx.moveTo(q[0],q[1])}ctx.closePath();ctx.fill()}
 function uv(v,u,w){return v[0].map((_,i)=>(1-u)*(1-w)*v[0][i]+u*(1-w)*v[1][i]+u*w*v[2][i]+(1-u)*w*v[3][i])}
 function tile(v,x,y,w,h,color){poly([uv(v,x,y),uv(v,x+w,y),uv(v,x+w,y+h),uv(v,x,y+h)],color)}
 function mesh(v,mat,detail=''){
  let id=part++,pal=VOX[mat],defs=[[0,3,2,1],[4,5,6,7],[0,1,5,4],[1,2,6,5],[2,3,7,6],[3,0,4,7]];
  v=v.map(world);
  for(let k=0;k<defs.length;k++){let q=defs[k].map(i=>v[i]),u=q[1].map((x,i)=>x-q[0][i]),w=q[2].map((x,i)=>x-q[0][i]),n=[u[1]*w[2]-u[2]*w[1],u[2]*w[0]-u[0]*w[2],u[0]*w[1]-u[1]*w[0]];
   if(n[0]*.22+n[1]*.52+n[2]<=0)continue;
   let depth=q.reduce((d,v)=>d+.22*v[0]+.52*v[1]+v[2],0)/4;
   let light=k===1?1:(n[1]>.1?0:2);faces.push({q,k,id,pal,depth,detail,light})
  }
 }
 function box(x,y,z,w,d,h,mat,detail=''){let l=x-w/2,r=x+w/2,f=y-d/2,b=y+d/2;mesh([[l,f,z],[r,f,z],[r,b,z],[l,b,z],[l,f,z+h],[r,f,z+h],[r,b,z+h],[l,b,z+h]],mat,detail)}
 // Cuboid limb between two joints; width is constant and the joint bends in the Y/Z plane.
 function beam(x,y,z,ey,ez,w,th,mat){let dy=ey-y,dz=ez-z,l=Math.hypot(dy,dz)||1,ny=-dz/l*th/2,nz=dy/l*th/2,ax=x-w/2,bx=x+w/2;
  let v=[[ax,y+ny,z+nz],[bx,y+ny,z+nz],[bx,ey+ny,ez+nz],[ax,ey+ny,ez+nz],[ax,y-ny,z-nz],[bx,y-ny,z-nz],[bx,ey-ny,ez-nz],[ax,ey-ny,ez-nz]];
  // Preserve outward winding even when limbs point downward or backward.
  mesh(v.slice(4).concat(v.slice(0,4)),mat)}
 if(monster){
  let phase=now*.007*(.65+(p.speed||1.55)*.42)+(p.id||0)*1.7,step=Math.sin(phase),bob=Math.sin(phase*2)*.65;
  if(kind==='oni'){
   // Huge block head, hollow open jaw, asymmetric crawling limbs and jagged square teeth.
   let run=Math.sin(now*.028),rise=Math.abs(run)*1.9;
   box(0,11,3+rise,25,25,15,'oniDark','oniSkin');box(0,22,3,18,12,10,'oni');
   for(let side of [-1,1]){let v=run*side;beam(side*18,4,14+rise,-7+v*10,6,10,9,'oni');beam(side*18,-7+v*10,6,-23+v*12,2,10,7,'oniDark');box(side*18,-25+v*12,.5,13,11,4,'oni','oniSkin');for(let j=-1;j<=1;j++)box(side*18+j*4,-32+v*12,.5,3,7,2.4,'oniDark');beam(side*8,22,9,34-v*9,5,8,8,'oni');box(side*8,37-v*9,1,9,12,4,'oniDark')}
   box(0,-12,13+rise,34,30,27,'oni','oniFace');box(0,-28,13+rise,29,3,18,'oniMouth','oniGape');box(0,-28,9+rise,32,8,5,'oniDark','oniJaw');box(0,-28,31+rise,32,6,4,'oniDark');box(-11,-26,32+rise,13,6,4,'oniDark');box(11,-26,32+rise,11,6,4,'oniDark');box(0,-30,25+rise,6,5,6,'oni');
   for(let j=-3;j<=3;j++){box(j*3.7,-30,28.5+rise,2.5,3,3+(j%2===0?1:0),'oniTeeth');box(j*3.7,-30,14+rise,2.6,3,3+(j%2!==0?1:0),'oniTeeth')}
  }else if(kind==='doctor'){
   // White coat, surgical scrubs and mask, crawling with alternating joints.
   box(0,4,3+bob,13,22,9,'coat','doctorCoat');box(0,15,2,11,9,7,'scrubs');
   for(let side of [-1,1]){let v=step*side;beam(side*9,-4,8+bob,-10+v*5,3,5,5,'coat');beam(side*9,-10+v*5,3,-20+v*7,2,5,4,'coat');box(side*9,-21+v*7,.6,6,6,3,'zombie','claws');beam(side*5,14,5,21-v*5,7,5.5,5,'scrubs');beam(side*5,21-v*5,7,26-v*6,1.7,5,4,'scrubs');box(side*5,27-v*6,.5,5,6,3,'boot')}
   box(0,-10,6+bob,12,12,12,'zombie','doctorFace');box(0,-9,17+bob,12.2,12,2.5,'mask');box(0,-16,7+bob,10,2,5,'mask','bloodyMask');
  }else if(kind==='worker'){
   // Upright lurch, orange high-visibility vest and yellow construction helmet.
   for(let side of [-1,1]){let v=step*side*5;beam(side*4,1,14,2+v,3,7,7,'zlegs');box(side*4,2+v,0,7,9,4,'boot');beam(side*10,0,23+bob,-12+v*.5,15,6,6,'torn');box(side*10,-13+v*.5,12,6,6,6,'zombie')}
   box(0,1,12+bob,15,10,15,'vest','safetyVest');box(0,0,27+bob,13,13,12,'zombie','zface');box(0,0,37+bob,17,16,3,'helmet');box(0,0,40+bob,13,13,4,'helmet');box(0,-2,44+bob,3,7,1,'reflect');box(0,-9,37+bob,5,3,3,'lamp','lamp');
  }else if(kind==='suit'){
   // Hovering hotel guest, formal suit and tie. No ordinary walking motion.
   let z=3+Math.sin(phase*.65)*2;ctx.globalAlpha=.84;
   box(0,0,z,11,7,10,'suit');box(0,0,z+9,15,9,16,'suit','formal');box(0,-5,z+12,5,2,12,'shirt');box(0,-6,z+13,2.5,1,8,'tie');
   for(let side of [-1,1]){beam(side*10,0,z+23,-5+Math.sin(phase*.5+side)*3,z+13,5,5,'suit');box(side*10,-6,z+10,5,5,4,'ghost')}
   box(0,0,z+25,13,12,13,'ghost','ghostFace');box(0,1,z+37,13.2,12,2.5,'ghair');
  }else if(kind==='spirit'){
   // Tall shrouded spectre, trailing floating cloth rather than feet.
   let z=4+Math.sin(phase*.7)*2.8;ctx.globalAlpha=.77;
   box(0,3,z,10,10,7,'ghost');box(0,2,z+6,13,11,9,'shroud');box(0,0,z+14,15,12,14,'shroud','folds');
   for(let side of [-1,1]){box(side*6,3,z+1+Math.sin(phase+side)*1.5,4,6,9,'ghost');beam(side*10,0,z+23,-7+Math.sin(phase+side)*4,z+13,5,5,'shroud');box(side*10,-8,z+10,5,6,5,'ghost')}
   box(0,0,z+28,14,13,14,'shroud','hood');box(0,-7,z+31,10,2,8,'ghair','spiritFace');
  }else{
   // Asymmetric low mutant, oversized claw, broken lab clothing and glowing implant.
   box(0,3,5+bob,19,19,13,'mutant','torn');box(0,13,2,13,9,8,'mutcloth');
   for(let side of [-1,1]){let v=step*side,large=side===1;beam(side*12,-3,13+bob,-11+v*5,5,large?9:5,large?8:5,'mutant');beam(side*12,-11+v*5,5,-21+v*7,3,large?8:5,large?7:4,'metal');box(side*12,-22+v*7,1,large?10:6,8,4,'mutant');for(let j=-1;j<=1;j++)box(side*12+j*3,-27+v*7,1,2,5,2,'metal');beam(side*7,13,7,24-v*6,3,7,6,'mutcloth');box(side*7,25-v*6,0,7,7,3,'mutant')}
   box(-2,-11,9+bob,15,12,14,'mutant','mutantFace');box(5,-11,19+bob,7,7,6,'metal');box(5,-15,20+bob,4,2,3,'toxin','implant');box(0,5,17+bob,7,12,4,'metal');box(0,5,21+bob,4,9,2,'toxin','implant');
  }
 }else{
  let phase=now*(p.sprint>0?.021:.012)+(p.x+p.y)*2,step=Math.sin(phase)*scale*(p.sprint>0?5.8:3.7),bob=Math.abs(Math.sin(phase))*scale*.7;
  for(let side of [-1,1]){let v=step*side;box(side*3.3,2+v,0,6,7,4,'boot');beam(side*3.3,1,12,2+v,3,6,6,'pants')}
  box(0,1,11+bob,13,8,12,'jacket','jacket');box(0,5,13+bob,10,4,9,'pack','pack');
  if(p.shove>0){for(let side of [-1,1]){beam(side*9,0,21,-20,19,5,5,'jacket');box(side*9,-22,17,5,6,5,'skin')}}else if(p.pushed>0){for(let side of [-1,1]){beam(side*10,0,21,10,25,5,5,'jacket');box(side*10,12,23,5,5,5,'skin')}}else{let punch=p.breaking?Math.max(0,Math.sin((1.2-p.breaking.remaining)*Math.PI*2*3.4)):0;let armY=p.breaking?-5-punch*16:2-step,armZ=p.breaking?17+punch*4:11;beam(-9,0,21+bob,armY,armZ,5,5,'jacket');box(-9,armY,armZ-2,5,5,4,'skin');
  beam(9,0,21+bob,-6+step*.45,15,5,5,'jacket');box(9,-7+step*.45,13,5,5,5,'skin');box(9,-10+step*.45,14,4,6,4,'lamp','lamp');}
  box(0,-.5,23+bob,12,12,12,'skin','face');box(0,.2,34+bob,12.2,12,2,'hair','hair');
 }
 faces.sort((a,b)=>a.depth-b.depth);
 for(let f of faces){let {q,k,id,pal,detail,light}=f;poly(q,pal[light]);let rand=rnd(id*137+k*53+981);
  for(let j=0;j<4;j++){let x=Math.floor(rand()*6)/8,y=Math.floor(rand()*6)/8;tile(q,x,y,.125+(j%2)*.125,.125,pal[j%2?2:1])}
  if(k===2&&(detail==='face'||detail==='zface')){
   // On the forward face, UV runs from bottom to top.
   tile(q,.15,.54,.23,.16,detail==='zface'?'#151d15':'#242a27');tile(q,.62,.54,.23,.16,detail==='zface'?'#151d15':'#242a27');
   tile(q,.2,.56,.08,.07,detail==='zface'?'#a8ae6b':'#cbd1c6');tile(q,.67,.56,.08,.07,detail==='zface'?'#a8ae6b':'#cbd1c6');
   tile(q,.36,.18,.28,.13,detail==='zface'?'#3c1a17':'#765647');if(detail==='zface'){tile(q,.45,0,.15,.2,'#802e26');tile(q,.12,.3,.13,.19,'#4a3025')}
  }
  if(detail==='zface'&&k===1){tile(q,.12,.13,.25,.25,'#46553a');tile(q,.63,.5,.24,.16,'#812e27')}
  if(detail==='oniFace'&&(k===2||k===1)){tile(q,.08,.55,.32,.24,'#100c23');tile(q,.59,.61,.29,.2,'#100c23');tile(q,.22,.63,.09,.08,'#e1d9f0');tile(q,.68,.67,.08,.08,'#e1d9f0');tile(q,.09,.84,.29,.09,'#292454');tile(q,.56,.86,.34,.08,'#292454');if(k===1){tile(q,.19,.1,.62,.25,'#120b20');for(let j=0;j<6;j++)tile(q,.22+j*.095,.12,.055,.065,'#d3cdb2')}}
  if(detail==='oniGape'&&k===2){tile(q,.1,.06,.8,.89,'#05030b');tile(q,.18,.12,.65,.18,'#35182e');for(let j=0;j<7;j++){tile(q,.09+j*.12,.76,.075,.15,'#ece6d3');tile(q,.09+j*.12,.07,.075,.13,'#c5bea9')}}
  if(detail==='oniSkin'){tile(q,.14,.35,.19,.19,'#27224e');tile(q,.61,.66,.24,.12,'#6568a5')}
  if(detail==='doctorFace'&&k===2){tile(q,.14,.55,.25,.17,'#14221b');tile(q,.62,.55,.25,.17,'#14221b');tile(q,.22,.57,.09,.08,'#b8d0a0');tile(q,.68,.57,.09,.08,'#b8d0a0')}
  if(detail==='doctorCoat'){tile(q,.12,.2,.2,.25,'#863c35');tile(q,.65,.5,.2,.13,'#a64c40');if(k===2){tile(q,.45,0,.1,.95,'#627b70');tile(q,.12,.63,.18,.13,'#d6e6dc')}}
  if(detail==='bloodyMask'){tile(q,.35,.13,.4,.3,'#87423b')}
  if(detail==='safetyVest'){tile(q,.05,.22,.9,.14,'#dce0bd');tile(q,.05,.7,.9,.12,'#dce0bd');if(k===2)tile(q,.46,0,.09,1,'#4b3c2b')}
  if(detail==='formal'&&k===2){tile(q,.2,.55,.23,.4,'#656a73');tile(q,.57,.55,.23,.4,'#656a73');tile(q,.45,.15,.1,.1,'#969b9b')}
  if(detail==='ghostFace'&&k===2){tile(q,.12,.53,.24,.23,'#192e3c');tile(q,.64,.53,.24,.23,'#192e3c');tile(q,.4,.17,.2,.21,'#263b49')}
  if(detail==='spiritFace'&&k===2){tile(q,.12,.48,.23,.19,'#d4ffff');tile(q,.65,.48,.23,.19,'#d4ffff')}
  if(detail==='hood'&&k===2){tile(q,.08,.12,.14,.8,'#7499aa');tile(q,.78,.12,.14,.8,'#7499aa')}
  if(detail==='folds'){tile(q,.16,.05,.1,.8,'#809eab');tile(q,.68,.08,.12,.8,'#7b9aa7')}
  if(detail==='mutantFace'&&k===2){tile(q,.1,.5,.28,.25,'#2b1c27');tile(q,.19,.56,.1,.1,'#d0ef7c');tile(q,.55,.18,.32,.25,'#3c2329');tile(q,.58,.22,.13,.09,'#b6af89')}
  if(detail==='implant'){tile(q,.2,.2,.6,.6,'#c6f28e')}
  if(detail==='torn'){tile(q,.17,.25,.19,.23,'#6d2b24');tile(q,.55,.49,.24,.12,'#3c241f')}
  if(detail==='jacket'&&k===2){tile(q,.46,.05,.08,.9,'#253b40');tile(q,.12,.25,.24,.26,'#344b4b')}
  if(detail==='pack'&&k===4){tile(q,.15,.15,.7,.12,'#9a9270');tile(q,.15,.65,.7,.1,'#30382a')}
  if(detail==='lamp'&&k===2)tile(q,.14,.14,.72,.72,'#fff3bb');
 }
 ctx.restore()
}
// Cache voxel poses as original pixel-art sprites rather than drawing hundreds of faces per frame.
const voxelCache=new Map(),VOXEL_LIMIT=192;
function human(p,t,moving,monster=false){
 const kind=monster?p.kind||'doctor':'player',heading=((Math.round((p.angle||0)*8/Math.PI)%16)+16)%16;
 const running=p.sprint>0,breaking=!!p.breaking,shove=p.shove>0,pushed=p.pushed>0,stunned=p.stun>0,animated=!stunned&&!shove&&!pushed&&(monster||moving||breaking),phase=animated?Math.floor(performance.now()/(kind==='oni'?58:running?70:100))%8:0;
 const punch=breaking?Math.floor(Math.max(0,1.2-p.breaking.remaining)*12)%8:0,key=[kind,heading,phase,running?1:0,breaking?punch+1:0,animated?1:0,shove?1:0,pushed?1:0,stunned?1:0].join(':');
 let sprite=voxelCache.get(key);if(!sprite){sprite=document.createElement('canvas');sprite.width=sprite.height=160;const c=sprite.getContext('2d');c.translate(80,80);c.scale(1.25,1.25);let q={x:0,y:0,angle:heading*Math.PI/8,kind,shove:shove?1:0,pushed:pushed?1:0,sprint:running?1:0,breaking:breaking?{remaining:1.2-punch/12}:null,speed:kind==='oni'?18:2.5};humanModel(q,39,animated?1:0,monster,c,phase*Math.PI*2/8/(kind==='oni'?.028:monster?.007*(.65+2.5*.42):running?.021:.012));voxelCache.set(key,sprite);if(voxelCache.size>VOXEL_LIMIT)voxelCache.delete(voxelCache.keys().next().value)}
 const size=128*t/39;ctx.save();ctx.imageSmoothingEnabled=false;ctx.translate(p.x*t,p.y*t);if(pushed)ctx.rotate(Math.sin(performance.now()*.025)*.18+.18);ctx.drawImage(sprite,-size/2,-size/2,size,size);if(shove||pushed||stunned){let age=performance.now(),col=stunned?'#ffe991':'#d6c5ad';ctx.fillStyle=col;for(let i=0;i<7;i++){let a=i*Math.PI*2/7+age*.006,r=t*(.34+(i%3)*.12);ctx.fillRect(Math.cos(a)*r-2,Math.sin(a)*r-2,4,4)}if(stunned){ctx.fillStyle='#ffe991';ctx.font='bold '+Math.max(10,t*.24)+'px monospace';ctx.textAlign='center';ctx.fillText('STUN',0,-t*.85);ctx.fillRect(-t*.35,-t*.7,t*.7*Math.min(1,p.stun/1.5),3)}}ctx.restore()
}
const ENV={
 'WARD 09':{label:'폐병원',floor:['#769b81','#aac9a5','#4f755d','#334c40'],wall:['#c4d2bc','#e3e7cb','#738e77','#476951'],light:'#c6f5c4',fog:'#9ed8a7',prop:'hospital'},
 'SUBLEVEL 4':{label:'침수된 지하 터널',floor:['#29485b','#4a7790','#1d3348','#142536'],wall:['#3b536a','#647d92','#263e58','#192c41'],light:'#6bbaff',fog:'#4f90bd',prop:'sewer'},
 'ASHEN HOTEL':{label:'폐호텔',floor:['#96592e','#c28d54','#6c3821','#482719'],wall:['#9e6339','#c89c67','#6d3b29','#47271d'],light:'#ffc278',fog:'#c2884d',prop:'hotel'},
 'THE MORGUE':{label:'영안실',floor:['#858da6','#c0cee0','#535a75','#353c57'],wall:['#a9aec7','#d8e3f1','#68738e','#424b69'],light:'#c2d3ff',fog:'#a5b8eb',prop:'morgue'},
 'BLACKSITE':{label:'지하 연구소',floor:['#4e5436','#888e49','#343b26','#262d20'],wall:['#828b41','#bbc86a','#505b32','#333e26'],light:'#e4ef6b',fog:'#b8cf54',prop:'lab'},
 'TRAINING WING':{label:'연습구역',floor:['#617866','#819181','#42564a','#304238'],wall:['#829082','#a4b19c','#596b5e','#3e5143'],light:'#d3ddbc',fog:'#a1b7b3',prop:'hospital'}
};
function environment(theme){return ENV[theme]||ENV['TRAINING WING']}
let mapCache=null,mapKey='',tileBank=new Map();
function pixelTile(e,wall,variant){
 let key=e.label+':'+wall+':'+variant;if(tileBank.has(key))return tileBank.get(key);
 let c=document.createElement('canvas');c.width=c.height=16;let p=c.getContext('2d'),r=rnd(601+variant*397+(wall?901:0)),pal=wall?e.wall:e.floor;
 function rect(x,y,w,h,color){p.fillStyle=color;p.fillRect(x,y,w,h)}
 rect(0,0,16,16,pal[0]);for(let j=0;j<75;j++){let x=Math.floor(r()*16),y=Math.floor(r()*16);rect(x,y,1+Math.floor(r()*3),1+Math.floor(r()*2),pal[1+Math.floor(r()*3)])}
 if(e.prop==='hotel'){for(let j=0;j<16;j+=4){rect(0,j,16,1,pal[3]);rect((j*3+variant)%12,j+1,1,3,pal[2]);rect(1,j+1,4,1,pal[1])}}
 else if(e.prop==='sewer'){for(let y=0;y<16;y+=5){rect(0,y,16,1,pal[3]);for(let x=(y%2)*4;x<16;x+=8)rect(x,y,1,5,pal[3])}if(variant%3===0){rect(2,10,4,3,'#3c564b');rect(3,11,3,1,'#536e53')}}
 else if(e.prop==='lab'){rect(0,0,16,1,pal[3]);rect(0,0,1,16,pal[3]);rect(2,2,1,1,pal[1]);rect(13,13,1,1,pal[1]);if(variant%3===0){rect(5,4,6,2,'#a39a52');rect(5,4,2,2,'#3c402e')}}
 else{let n=e.prop==='morgue'?8:4;for(let j=0;j<16;j+=n){rect(j,0,1,16,pal[3]);rect(0,j,16,1,pal[3]);rect(j+1,1,1,2,pal[1])}}
 if(wall){rect(0,0,16,1,pal[1]);rect(0,15,16,1,pal[3]);rect(0,0,1,16,pal[1]);rect(15,0,1,16,pal[3])}
 tileBank.set(key,c);return c
}
function blockFace(c,pts,col){c.fillStyle=col;c.beginPath();pts.forEach(([x,y],i)=>i?c.lineTo(x,y):c.moveTo(x,y));c.closePath();c.fill()}
function mapBlock(c,x,y,w,d,h,cols){let a=h*.35,b=h*.65;blockFace(c,[[x,y+d],[x+w,y+d],[x+w+a,y+d+b],[x+a,y+d+b]],cols[2]);blockFace(c,[[x+w,y],[x+w+a,y+b],[x+w+a,y+d+b],[x+w,y+d]],cols[3]);c.fillStyle=cols[0];c.fillRect(x,y,w,d);c.fillStyle=cols[1];c.fillRect(x,y,w,Math.max(1,d*.12));c.fillRect(x,y,Math.max(1,w*.1),d)}
function propArt(c,t,kind,seed){let v=t/32;c.save();c.scale(v,v);c.translate(-16,-16);
 function b(x,y,w,d,h,pal){mapBlock(c,x,y,w,d,h,pal)}
 function px(x,y,w,h,color){c.fillStyle=color;c.fillRect(x,y,w,h)}
 const steel=['#778d8b','#b8c7bf','#3f5757','#293d3e'],wood=['#77523b','#ad8056','#4a3025','#35231c'],dark=['#33464a','#607b78','#213135','#172428'],pale=['#b5beb1','#e0ddd0','#65766c','#46574e'];
 if(kind==='hospital'){b(2,4,13,7,4,steel);b(3,3,11,6,3,pale);b(3,2,3,6,2,['#dedcd1','#faf2df','#a5a59a','#777b70']);px(8,5,3,2,'#713d35');b(23,20,5,5,5,steel);px(23,19,5,1,'#a6bcb2')}
 else if(kind==='sewer'){b(0,3,29,4,4,dark);for(let x of [4,14,24])b(x,2,3,6,3,steel);px(17,20,11,6,'#31576f');px(20,18,6,2,'#31576f');px(19,21,7,1,'#678da4');px(24,24,3,1,'#496f84');for(let j=0;j<3;j++)px(2,19+j*3,7,1,'#7a8c92')}
 else if(kind==='hotel'){b(2,3,14,7,6,wood);b(2,2,14,2,2,['#70312b','#985449','#4b1c1a','#311211']);b(23,20,5,5,4,wood);b(24,19,3,3,4,['#c6a468','#ebc783','#846139','#573a25']);px(4,23,4,2,'#b38d55')}
 else if(kind==='morgue'){for(let j=0;j<3;j++){b(2+j*5,3,5,8,5,steel);px(3+j*5,6,2,1,'#d5e1de')}b(20,22,8,4,5,steel);b(20,20,8,4,2,pale)}
 else if(kind==='lab'){b(2,3,12,8,6,dark);b(4,2,8,5,4,['#55724a','#90ac64','#2e4830','#263726']);px(5,3,5,1,'#abc677');px(4,8,2,1,'#d4b864');px(8,8,1,1,'#a14835');b(22,20,6,7,5,steel);for(let j=0;j<3;j++)px(23,21+j*2,4,1,'#c2b257')}
 c.restore()
}
function drawFloor(w,t,c){
 let g=w.grid,e=environment(w.theme);c.imageSmoothingEnabled=false;
 for(let y=0;y<g.length;y++)for(let x=0;x<g[y].length;x++){
  let a=x*t,b=y*t,v=(x*17+y*31)%8;if(g[y][x])continue;
  c.drawImage(pixelTile(e,false,v),a,b,t+.5,t+.5);
  if(e.prop==='hotel'&&(x+y)%3===0){c.fillStyle='#63312d';c.fillRect(a+t*.25,b,t*.5,t);c.fillStyle='#af884f';c.fillRect(a+t*.25,b,t/16,t);c.fillRect(a+t*.69,b,t/16,t)}
  if((x*17+y*31)%17===0){c.fillStyle='#652b25';c.fillRect(a+t*.375,b+t*.5,t/8,t/16);c.fillRect(a+t*.5,b+t*.4375,t/16,t/8)}
  if((x*17+y*41)%8===0){c.save();c.translate(a+t*.5,b+t*.5);c.rotate((x+y)%4*Math.PI/2);propArt(c,t,e.prop,x*19+y*31);c.restore()}
 }
 for(let y=0;y<g.length;y++)for(let x=0;x<g[y].length;x++){
  if(!g[y][x])continue;let a=x*t,b=y*t,v=(x*17+y*31)%8,h=t*.34;
  c.fillStyle=e.wall[3];c.fillRect(a,b,t+.5,t+.5);c.drawImage(pixelTile(e,true,v),a,b,t+.5,t+.5);
  if(g[y+1]?.[x]===0){c.fillStyle=e.wall[2];c.fillRect(a,b+t-h,t,h);for(let j=0;j<4;j++){c.fillStyle=e.wall[3];c.fillRect(a+j*t/4,b+t-h,t/32,h)}c.fillStyle=e.wall[1];c.fillRect(a,b+t-h,t,t/24);c.fillStyle=e.wall[3];c.fillRect(a,b+t-t/16,t,t/16)}
  if(g[y]?.[x+1]===0){c.fillStyle=e.wall[3];c.fillRect(a+t*.82,b,t*.18,t);c.fillStyle=e.wall[2];c.fillRect(a+t*.82,b,t/24,t)}
  if(g[y-1]?.[x]===0){c.fillStyle=e.wall[1];c.fillRect(a,b,t,t/16)}
  if(g[y]?.[x-1]===0){c.fillStyle=e.wall[1];c.fillRect(a,b,t/16,t)}
  if((x*7+y*19)%13===0){let u=t/16;c.fillStyle='#1b2523';c.fillRect(a+5*u,b+7*u,6*u,3*u);c.fillStyle=e.light;c.fillRect(a+6*u,b+8*u,4*u,u)}
 }
}
function drawBreaking(p,w,t,now){if(!p?.breaking)return;let b=p.breaking,x=b.x*t,y=b.y*t,u=Math.max(0,Math.min(1,1-b.remaining/1.2)),r=rnd(b.x*137+b.y*89);ctx.save();ctx.strokeStyle='#171713';ctx.lineWidth=Math.max(1.3,t*.045);ctx.lineCap='square';for(let i=0;i<Math.ceil(u*11);i++){let a=r()*Math.PI*2,l=t*(.12+r()*.45);ctx.beginPath();ctx.moveTo(x+t*.5,y+t*.5);ctx.lineTo(x+t*.5+Math.cos(a)*l*.6,y+t*.5+Math.sin(a)*l*.6);ctx.lineTo(x+t*.5+Math.cos(a+.3)*l,y+t*.5+Math.sin(a+.3)*l);ctx.stroke()}for(let j=0;j<9;j++){let a=r()*Math.PI*2,d=t*(.2+r()*.45),f=((1.2-b.remaining)*3.4+j*.11)%1;ctx.globalAlpha=1-f;ctx.fillStyle=environment(w.theme).wall[j%4];let q=t*(.04+r()*.055);ctx.fillRect(x+t*.5+Math.cos(a)*d*f,y+t*.5+Math.sin(a)*d*f,q,q)}ctx.globalAlpha=1;ctx.strokeStyle='#e8c385';ctx.lineWidth=1;ctx.strokeRect(x+1,y+1,t-2,t-2);ctx.fillStyle='#252018';ctx.fillRect(x+t*.12,y+t*.86,t*.76,t*.08);ctx.fillStyle='#f1cc86';ctx.fillRect(x+t*.12,y+t*.86,t*.76*u,t*.08);ctx.restore()}
const gridSignatures=new WeakMap();function gridSignature(g){let k=gridSignatures.get(g);if(k===undefined){k=g.toString();gridSignatures.set(g,k)}return k}
function floorMap(w,t){let k=w.theme+':'+gridSignature(w.grid);if(mapKey!==k){let c=document.createElement('canvas');c.width=c.height=w.grid.length*32+1;mapCache=c;mapKey=k;drawFloor(w,32,c.getContext('2d'))}ctx.save();ctx.imageSmoothingEnabled=false;let z=w.grid.length*t;ctx.drawImage(mapCache,0,0,z,z);ctx.restore()}
const PLAYER_VISION=3.4,PLAYER_VISION_BOOST=5.8;
function sightRadius(p){return p.light>0?PLAYER_VISION_BOOST:PLAYER_VISION}
function rayStop(g,x,y,dx,dy,limit){
 let cx=Math.floor(x),cy=Math.floor(y),blocked=(a,b)=>g[b]?.[a]!==0;if(blocked(cx,cy))return 0;
 let sx=dx>0?1:-1,sy=dy>0?1:-1,tx=Math.abs(dx)>1e-10?((sx>0?cx+1:cx)-x)/dx:Infinity,ty=Math.abs(dy)>1e-10?((sy>0?cy+1:cy)-y)/dy:Infinity,stepx=Math.abs(dx)>1e-10?Math.abs(1/dx):Infinity,stepy=Math.abs(dy)>1e-10?Math.abs(1/dy):Infinity;
 while(Math.min(tx,ty)<=limit){if(Math.abs(tx-ty)<1e-8){if(blocked(cx+sx,cy)||blocked(cx,cy+sy)||blocked(cx+sx,cy+sy))return Math.max(0,tx);cx+=sx;cy+=sy;tx+=stepx;ty+=stepy}else if(tx<ty){cx+=sx;if(blocked(cx,cy))return Math.max(0,tx);tx+=stepx}else{cy+=sy;if(blocked(cx,cy))return Math.max(0,ty);ty+=stepy}}return limit
}
function visibility(g,p,a,max){return rayStop(g,p.x,p.y,Math.cos(a),Math.sin(a),max)}
let visionGeometry=null;
function polyLight(g,p,t,wallFace=false){
 let radius=sightRadius(p),key=gridSignature(g)+'|'+p.x+'|'+p.y+'|'+radius;
 if(visionGeometry?.key!==key){let angles=[];for(let i=0;i<144;i++)angles.push(i*Math.PI/72);
  for(let y=Math.floor(p.y-radius);y<=Math.ceil(p.y+radius);y++)for(let x=Math.floor(p.x-radius);x<=Math.ceil(p.x+radius);x++){
   if(Math.hypot(x-p.x,y-p.y)>radius+.2)continue;
   if(![g[y-1]?.[x-1],g[y-1]?.[x],g[y]?.[x-1],g[y]?.[x]].some(v=>v===1))continue;
   let a=(Math.atan2(y-p.y,x-p.x)+Math.PI*2)%(Math.PI*2);for(let d of [-.00002,0,.00002])angles.push((a+d+Math.PI*2)%(Math.PI*2))
  }
  angles.sort((a,b)=>a-b);let rays=angles.map(a=>[Math.cos(a),Math.sin(a),visibility(g,p,a,radius)]);visionGeometry={key,rays}
 }
 ctx.beginPath();let i=0;for(let [dx,dy,d0] of visionGeometry.rays){let d=wallFace&&d0<radius?Math.min(radius,d0+.16):d0,x=(p.x+dx*d)*t,y=(p.y+dy*d)*t;i++?ctx.lineTo(x,y):ctx.moveTo(x,y)}ctx.closePath();ctx.clip();
 ctx.beginPath();ctx.arc(p.x*t,p.y*t,radius*t,0,Math.PI*2);ctx.clip()
}
function entityVisible(w,p,q){return !p||p.lights_on||monsterSees(w.grid,p,q,sightRadius(p))}
function clipWallCells(g,p,t){let r=sightRadius(p);ctx.beginPath();for(let y=Math.max(0,Math.floor(p.y-r));y<=Math.min(g.length-1,Math.floor(p.y+r));y++)for(let x=Math.max(0,Math.floor(p.x-r));x<=Math.min(g[y].length-1,Math.floor(p.x+r));x++)if(g[y][x])ctx.rect(x*t,y*t,t,t);ctx.clip()}
const EXIT_ART={
 'WARD 09':{kind:'hospital',frame:'#b7c9bb',edge:'#546d60',leaf:'#35785a',sign:'#1c8a56',label:'EXIT',halo:'#ceffd8'},
 'SUBLEVEL 4':{kind:'sewer',frame:'#677987',edge:'#293d4b',leaf:'#b68c37',sign:'#c29834',label:'WAY OUT',halo:'#ffe6a1'},
 'ASHEN HOTEL':{kind:'hotel',frame:'#ad7644',edge:'#553322',leaf:'#703c2a',sign:'#b58a4a',label:'LOBBY',halo:'#ffe7ac'},
 'THE MORGUE':{kind:'morgue',frame:'#b5c3d8',edge:'#526276',leaf:'#7e91a9',sign:'#729ab8',label:'EXIT',halo:'#e0eeff'},
 'BLACKSITE':{kind:'lab',frame:'#7b8370',edge:'#343f35',leaf:'#626d48',sign:'#87b753',label:'EVAC',halo:'#e7ffad'}
};
function exitDesign(w){return EXIT_ART[w.theme]||EXIT_ART['WARD 09']}
function drawExit(w,t,now=performance.now(),foreground=false){
 const [x,y]=w.exit,e=exitDesign(w),pulse=.88+.12*Math.sin(now*.003);ctx.save();ctx.translate(x*t,y*t);ctx.scale(t/49,t/49);
 if(!foreground){const glow=ctx.createRadialGradient(0,0,3,0,0,66);glow.addColorStop(0,'#fffff6ed');glow.addColorStop(.25,e.halo+'b0');glow.addColorStop(.6,e.halo+'36');glow.addColorStop(1,e.halo+'00');ctx.fillStyle=glow;ctx.fillRect(-66,-66,132,132);}
 function r(x,y,w,h,c){ctx.fillStyle=c;ctx.fillRect(x,y,w,h)}
 function poly(points,c){ctx.fillStyle=c;ctx.beginPath();points.forEach(([x,y],i)=>i?ctx.lineTo(x,y):ctx.moveTo(x,y));ctx.closePath();ctx.fill()}
 poly([[-16,4],[16,4],[31,30],[-31,30]],e.halo+'48');poly([[-12,3],[12,3],[20,29],[-20,29]],'#fff9dc73');
 r(-25,-43,50,49,e.edge);r(-22,-46,44,49,e.frame);r(-17,-39,34,43,'#fffbe3');
 let light=ctx.createLinearGradient(0,-38,0,7);light.addColorStop(0,'#fffdf0');light.addColorStop(.55,'#ffffff');light.addColorStop(1,e.halo);ctx.fillStyle=light;ctx.fillRect(-15,-38,30,43);
 r(-22,5,44,5,e.frame);r(-20,6,40,2,'#fff9e5');r(-24,10,48,4,e.halo);
 if(e.kind==='hospital'){
   poly([[-22,-39],[-32,-30],[-32,14],[-22,4]],e.leaf);poly([[22,-39],[32,-30],[32,14],[22,4]],e.leaf);
   r(-30,-26,5,13,'#9edac4');r(25,-26,5,13,'#9edac4');r(-28,-3,4,2,'#dbebd4');r(24,-3,4,2,'#dbebd4');
 }else if(e.kind==='sewer'){
   r(-26,-43,6,49,'#414e54');r(20,-43,6,49,'#414e54');for(let i=0;i<5;i++){r(-26,-42+i*9,6,4,'#dcad49');r(20,-42+i*9,6,4,'#dcad49')}
   poly([[-22,-37],[-35,-29],[-35,13],[-22,4]],'#566773');r(-32,-20,7,3,'#d7bd6a');r(-30,-24,3,11,'#d7bd6a');r(-22,-40,44,5,'#657a87');
 }else if(e.kind==='hotel'){
   r(-26,-42,5,49,'#6a3f2b');r(21,-42,5,49,'#6a3f2b');r(-27,-45,54,5,'#d7a86b');r(-23,-49,46,4,'#926638');
   poly([[-22,-39],[-34,-30],[-34,13],[-22,4]],e.leaf);poly([[22,-39],[34,-30],[34,13],[22,4]],e.leaf);
   r(-31,-24,5,15,'#b98452');r(26,-24,5,15,'#b98452');r(-26,-2,3,3,'#ffda87');r(23,-2,3,3,'#ffda87');
   r(-18,12,36,15,'#7d302d');r(-18,12,3,15,'#dbad61');r(15,12,3,15,'#dbad61');
 }else if(e.kind==='morgue'){
   r(-25,-43,7,49,'#8496b1');r(18,-43,7,49,'#8496b1');poly([[-22,-38],[-35,-30],[-35,12],[-22,4]],e.leaf);
   for(let i=0;i<3;i++)r(-33,-25+i*11,9,2,'#c6d2e4');r(-31,-5,8,4,'#3b5269');r(18,-12,5,7,'#d8eafa');r(-22,-42,44,3,'#d5e4f1');
 }else{
   r(-26,-44,8,50,'#4e5949');r(18,-44,8,50,'#4e5949');for(let i=0;i<5;i++){r(-25,-41+i*9,5,4,'#b4c76e');r(20,-41+i*9,5,4,'#b4c76e')}
   poly([[-22,-38],[-33,-34],[-33,7],[-22,4]],e.leaf);poly([[22,-38],[33,-34],[33,7],[22,4]],e.leaf);
   r(-32,-19,7,5,'#c5f880');r(25,-19,7,5,'#c5f880');r(25,-11,7,3,'#7c9b58');
 }
 r(-23,-58,46,11,e.sign);r(-22,-57,44,1,e.halo);ctx.fillStyle='#fffdf4';ctx.font='bold 7px monospace';ctx.textAlign='center';ctx.textBaseline='middle';ctx.fillText(e.label,0,-52);
 for(let j=0;j<9;j++){let a=j*2.399,ph=(now*.0008+j*.137)%1,d=5+ph*37;ctx.globalAlpha=(1-ph)*pulse;let size=j%3===0?2.5:1.5;r(Math.cos(a)*d,7-Math.sin(a)*d*.6-ph*14,size,size,j%2?e.halo:'#fffdf5')}
 ctx.globalAlpha=1;ctx.restore()
}
function exitVisible(w,p){return entityVisible(w,p,{x:w.exit[0],y:w.exit[1]})}
// Identical yellow mystery pickup for every item type; draw above lighting, not through walls.
let pickupSprite=null;
function getPickupSprite(){if(pickupSprite)return pickupSprite;let c=document.createElement('canvas');c.width=c.height=64;let p=c.getContext('2d'),g=p.createRadialGradient(32,32,4,32,32,31);g.addColorStop(0,'#ffdf55aa');g.addColorStop(.45,'#ffc83055');g.addColorStop(1,'#ffc83000');p.fillStyle=g;p.fillRect(0,0,64,64);p.fillStyle='#181c20';p.strokeStyle='#ffe465';p.lineWidth=3;p.beginPath();p.moveTo(32,12);p.lineTo(52,32);p.lineTo(32,52);p.lineTo(12,32);p.closePath();p.fill();p.stroke();p.fillStyle='#fff08a';p.font='bold 27px monospace';p.textAlign='center';p.textBaseline='middle';p.fillText('?',32,32);pickupSprite=c;return c}
function drawPickups(w,t,me,now){let sprite=getPickupSprite(),r=t*.42;ctx.save();ctx.imageSmoothingEnabled=true;for(let it of w.items||[]){if(!entityVisible(w,me,it))continue;let a=it.x*t,b=it.y*t;ctx.drawImage(sprite,a-r,b-r,r*2,r*2)}ctx.restore()}
function objects(w,t,mobs,players,me){if(!me||exitVisible(w,me))drawExit(w,t);for(let m of mobs){let spectral=['suit','spirit'].includes(m.kind);for(let j=0;j<(m.trail||[]).length;j++){let [bx,by]=m.trail[j];if(!entityVisible(w,me,{x:bx,y:by}))continue;let age=(j+1)/m.trail.length,xx=bx*t,yy=by*t,r=t*(.045+.035*Math.sin(j*2.7)**2);ctx.save();ctx.globalAlpha=.18+age*.54;let stain=ctx.createRadialGradient(xx,yy,0,xx,yy,r*2.7);stain.addColorStop(0,spectral?'#95cbd8':'#6b1717');stain.addColorStop(.5,spectral?'#4c829b':'#3c1010');stain.addColorStop(1,spectral?'#31597000':'#23060700');ellipse(xx,yy,r*2.7,r*1.6,stain);if(j%2===0&&!spectral){ellipse(xx+t*.085,yy-t*.045,r*.47,r*.7,'#681b17');ellipse(xx-t*.06,yy+t*.09,r*.35,r*.45,'#4e1111')}ctx.restore()}if(entityVisible(w,me,m))human(m,t,1,true)}for(let p of players){if(!entityVisible(w,me,p))continue;if(!p.dead_until)human(p,t,p.moving?1:0);ctx.fillStyle=p.dead_until?'#ad5750':'#e0e3ce';ctx.font='bold 11px sans-serif';ctx.textAlign='center';ctx.fillText(p.name+(p.dead_until?' [DEAD]':''),p.x*t,p.y*t-t*.38);if(p.trapUntil>performance.now()){ctx.fillStyle='#ff7770';ctx.font='bold 10px sans-serif';ctx.fillText(p.trapEffect==='hands'?'HANDS!':'SCARED!',p.x*t,p.y*t-t*.65)}}}
function vignette(){let g=ctx.createRadialGradient(W*.5,H*.48,Math.min(W,H)*.18,W*.5,H*.5,Math.max(W,H)*.65);g.addColorStop(0,'#0000');g.addColorStop(1,'#000e');ctx.fillStyle=g;ctx.fillRect(0,0,W,H)}
function backdrop(){ctx.fillStyle='#080d0d';ctx.fillRect(0,0,W,H);let g=ctx.createRadialGradient(W*.5,H*.38,10,W*.5,H*.4,W*.75);g.addColorStop(0,'#39403b');g.addColorStop(.48,'#1a2523');g.addColorStop(1,'#030607');ctx.fillStyle=g;ctx.fillRect(0,0,W,H);let vanX=W*.5,vanY=H*.35;for(let k=0;k<10;k++){let z=1-k*.095,a=W*.5*z,b=H*.65*z;ctx.strokeStyle='rgba(90,103,93,'+(.25*z)+')';ctx.lineWidth=8*z;ctx.strokeRect(vanX-a,vanY-b*.7,a*2,b*1.7);ctx.fillStyle='#02060544';ctx.fillRect(vanX-a,vanY-b*.7,a*.13,b*1.7);ctx.fillRect(vanX+a*.87,vanY-b*.7,a*.13,b*1.7)}ctx.strokeStyle='#82938420';ctx.lineWidth=1;for(let i=-10;i<=10;i++){ctx.beginPath();ctx.moveTo(vanX,vanY);ctx.lineTo(vanX+i*W*.23,H);ctx.stroke()}for(let i=0;i<7;i++){let y=vanY+Math.pow(i/6,2)*(H-vanY);ctx.beginPath();ctx.moveTo(0,y);ctx.lineTo(W,y);ctx.stroke()}let f=ctx.createRadialGradient(vanX,vanY+H*.1,0,vanX,vanY+H*.1,H*.35);f.addColorStop(0,'#b0b8a122');f.addColorStop(1,'#0000');ctx.fillStyle=f;ctx.fillRect(0,0,W,H);vignette()}
let revealCache=null,revealWorld=null;
function mapReveal(w,p,t,cx,cy,now,mobs){
 if(revealWorld!==gridSignature(w.grid)+'|'+w.theme){let c=document.createElement('canvas');c.width=c.height=w.grid.length*24+2;drawFloor(w,24,c.getContext('2d'));revealCache=c;revealWorld=gridSignature(w.grid)+'|'+w.theme}
 let remaining=p.overview||0;if(remaining<=0||p.dead)return;
 // A rapid zoom-out followed by a short full-map view and a smooth return.
 let progress=Math.max(0,Math.min(1,(5-remaining)/.32,remaining/.35)),ease=progress*progress*(3-2*progress),n=w.grid.length;
 let full=Math.min((W-24)/n,(H-230)/n);full=Math.max(3,full);
 let z=t+(full-t)*ease,x=cx+((W-full*n)/2-cx)*ease,y=cy+((H-full*n)/2-cy-10)*ease;
 ctx.save();ctx.globalAlpha=Math.min(1,ease*3);ctx.fillStyle='#050b0c';ctx.fillRect(0,0,W,H);ctx.imageSmoothingEnabled=false;ctx.drawImage(revealCache,x,y,z*n,z*n);
 let ex=x+w.exit[0]*z,ey=y+w.exit[1]*z,px=x+p.x*z,py=y+p.y*z,r=Math.max(4,z*.36);
 ctx.strokeStyle='#fff1a7';ctx.lineWidth=2;ctx.strokeRect(ex-r,ey-r,2*r,2*r);ctx.fillStyle='#fff1a7';ctx.font='bold 11px monospace';ctx.textAlign='center';ctx.fillText('EXIT',ex,ey-r-5);
 // Live enemies: high-contrast red directional markers, amber for stunned enemies.
 for(let m of mobs||[]){let mx=x+m.x*z,my=y+m.y*z,angle=Number.isFinite(m.angle)?m.angle:0,mr=Math.max(4.2,z*.42);ctx.save();ctx.translate(mx,my);ctx.rotate(angle);ctx.fillStyle=m.stun>0?'#ffcc66':'#ff4048';ctx.strokeStyle='#24090d';ctx.lineWidth=Math.max(1.3,mr*.24);ctx.beginPath();ctx.moveTo(mr*1.25,0);ctx.lineTo(-mr*.75,-mr*.78);ctx.lineTo(-mr*.4,0);ctx.lineTo(-mr*.75,mr*.78);ctx.closePath();ctx.fill();ctx.stroke();ctx.restore()}
 ctx.fillStyle='#fff2a1';ctx.beginPath();ctx.arc(px,py,r,0,Math.PI*2);ctx.fill();ctx.strokeStyle='#111b18';ctx.lineWidth=1.5;ctx.stroke();ctx.fillStyle='#fff7ca';ctx.fillText('YOU',px,py+r+12);
 ctx.fillStyle='#ffdf55';ctx.font='bold 15px monospace';ctx.fillText('RARE · MAP REVEAL  '+Math.ceil(remaining)+'s',W/2,Math.max(140,(H-full*n)/2-15));ctx.font='bold 11px system-ui';ctx.fillStyle='#ff777e';ctx.fillText('▲ MONSTERS  '+(mobs||[]).length,W/2,y+z*n+18);ctx.restore()
}
function drawCalls(me,t,cx,cy,now,provided=null){
 if(me.dead)return;
 ctx.save();ctx.font='bold 13px system-ui,sans-serif';ctx.textAlign='center';ctx.textBaseline='middle';let centerX=cx+me.x*t,centerY=cy+me.y*t,placed=[];
 for(let c of (practice?practice.calls.map(v=>({...v,remaining:(v.until-now)/1000})):(provided||S.calls||[]).map(v=>({...v,remaining:v.remaining-Math.max(0,(now-snapshotAt)/1000)})))){if(c.remaining<=0)continue;let tx=cx+c.x*t,ty=cy+c.y*t,dx=tx-centerX,dy=ty-centerY,L=Math.hypot(dx,dy)||1,ux=dx/L,uy=dy/L;
  // If the caller is beyond the viewport, attach the speech bubble to the matching edge.
  let bw=116,bh=44,left=68,right=W-68,top=148,bottom=Math.max(top+10,H-180);
  let inside=tx>=left&&tx<=right&&ty>=top+38&&ty<=bottom+38;
  let x,y;if(inside){x=tx;y=ty-38}else{let ox=Math.max(left,Math.min(right,centerX)),oy=Math.max(top,Math.min(bottom,centerY));let limits=[ux>0?(right-ox)/ux:ux<0?(left-ox)/ux:Infinity,uy>0?(bottom-oy)/uy:uy<0?(top-oy)/uy:Infinity];let d=Math.max(0,Math.min(...limits));x=ox+ux*d;y=oy+uy*d;}
  for(let j=0;j<placed.length;j++){let q=placed[j];if(Math.abs(x-q.x)<bw&&Math.abs(y-q.y)<bh+4){let ny=y+bh+6;if(ny>bottom)ny=y-bh-6;y=Math.max(top,Math.min(bottom,ny))}}placed.push({x,y});
  let a=Math.max(.15,Math.min(1,c.remaining*3));ctx.globalAlpha=a;ctx.shadowColor='#91d5ed';ctx.shadowBlur=12;ctx.fillStyle='#142e38';ctx.strokeStyle='#b0eaff';ctx.lineWidth=1.6;ctx.beginPath();ctx.roundRect(x-bw/2,y-bh/2,bw,bh,9);ctx.fill();ctx.stroke();ctx.shadowBlur=0;
  let ax=inside?0:ux,ay=inside?1:uy,den=Math.max(Math.abs(ax)/(bw/2),Math.abs(ay)/(bh/2),.001),sx=x+ax/den,sy=y+ay/den;ctx.fillStyle='#b0eaff';ctx.beginPath();ctx.moveTo(sx-ay*6,sy+ax*6);ctx.lineTo(sx+ax*13,sy+ay*13);ctx.lineTo(sx+ay*6,sy-ax*6);ctx.closePath();ctx.fill();
  ctx.fillStyle='#ecfcff';ctx.font='bold 14px system-ui,sans-serif';ctx.fillText("I'M HERE!",x,y-5);ctx.fillStyle='#b0d4dc';ctx.font='10px system-ui,sans-serif';ctx.fillText(String(c.name).slice(0,15),x,y+11);
 }
 if(now<callSentUntil){ctx.globalAlpha=Math.min(1,(callSentUntil-now)/300);ctx.fillStyle='#d1f6ff';ctx.font='bold 13px system-ui,sans-serif';ctx.fillText('CALL SENT',W/2,H-153)}
 ctx.restore()
}
let moveMode=false,moveSelection=null,movePointer=null,moveRound=null,adminMap=null,raidMode=false,raidDirection='right',raidHover=null,raidPending=0;

function adminEntity(sel){if(!sel)return null;return (sel.entity==='player'?S.players||[]:S.mobs||[]).find(q=>(sel.entity==='player'?q.slot:q.id)===sel.id)}
function mapPoint(e){let r=C.getBoundingClientRect();return {x:(e.clientX-r.left)*W/r.width,y:(e.clientY-r.top)*H/r.height}}
function adminCell(pos){let m=adminMap;if(!m)return null;let x=Math.floor((pos.x-m.cx)/m.t),y=Math.floor((pos.y-m.cy)/m.t);return {x,y,valid:S.world?.grid[y]?.[x]===0}}
function pickAdmin(pos){let m=adminMap;if(!m)return null;let found=[];for(let q of S.players||[])if(!q.dead)found.push({entity:'player',id:q.slot,q});for(let q of S.mobs||[])found.push({entity:'monster',id:q.id,q});return found.map(v=>({...v,d:Math.hypot(pos.x-(m.cx+v.q.x*m.t),pos.y-(m.cy+v.q.y*m.t))})).filter(v=>v.d<=Math.max(10,m.t*.68)).sort((a,b)=>a.d-b.d)[0]||null}
function commitRelocation(pos){let c=adminCell(pos);if(!moveSelection||!c?.valid){notice.textContent='통로를 선택하세요.';if($('#moveStatus'))$('#moveStatus').textContent=notice.textContent;return false}send({type:'relocate',round_id:S.round_id,entity:moveSelection.entity,id:moveSelection.id,x:c.x+.5,y:c.y+.5});moveSelection=null;return true}
function adminMapDown(e){if(e.button!==undefined&&e.button!==0)return;if((!moveMode&&!raidMode)||!authed||!connected||S.phase!=='running'||S.countdown>0||!adminMap)return;let pos=mapPoint(e);if(raidMode){let c=adminCell(pos),horizontal=['left','right'].includes(raidDirection),lane=horizontal?c?.y:c?.x,n=S.world.grid.length;if(!c||c.x<0||c.x>=n||c.y<0||c.y>=n||lane<1||lane>=n-1||S.raid||performance.now()<raidPending)return;raidPending=performance.now()+1000;send({type:'raid',round_id:S.round_id,direction:raidDirection,lane});raidMode=false;raidHover=null;op.dataset.key='';updateUI();return}let hit=pickAdmin(pos);if(hit){moveSelection={entity:hit.entity,id:hit.id};movePointer={id:e.pointerId,start:pos,pos,drag:false};C.setPointerCapture?.(e.pointerId)}else if(moveSelection)commitRelocation(pos)}
function adminMapMove(e){if(raidMode&&adminMap)raidHover=adminCell(mapPoint(e));if(!movePointer||movePointer.id!==e.pointerId)return;movePointer.pos=mapPoint(e);if(Math.hypot(movePointer.pos.x-movePointer.start.x,movePointer.pos.y-movePointer.start.y)>5)movePointer.drag=true}
function adminMapUp(e){if(!movePointer||movePointer.id!==e.pointerId)return;let drag=movePointer.drag||Math.hypot(mapPoint(e).x-movePointer.start.x,mapPoint(e).y-movePointer.start.y)>5;movePointer=null;if(drag)commitRelocation(mapPoint(e))}
if(role==='admin'){C.addEventListener('pointerdown',adminMapDown);C.addEventListener('pointermove',adminMapMove);C.addEventListener('pointerup',adminMapUp);C.addEventListener('pointercancel',()=>{movePointer=null;moveSelection=null});addEventListener('keydown',e=>{if(e.key==='Escape'){moveSelection=null;movePointer=null;raidMode=false;raidHover=null;op.dataset.key='';updateUI()}})}
function drawAdminHandles(t,cx,cy){
 adminMap={t,cx,cy};C.style.cursor=moveMode||raidMode?'crosshair':'default';
 let status=$('#moveStatus');if(status&&!moveSelection&&status.dataset.count!==String(S.relocations||0)){status.dataset.count=String(S.relocations||0);status.textContent='이동 횟수 '+(S.relocations||0)}
 ctx.save();ctx.textAlign='center';ctx.textBaseline='middle';ctx.font='bold '+Math.max(10,Math.min(15,t*.44))+'px monospace';
 for(let [kind,list] of [['player',S.players||[]],['monster',S.mobs||[]]])for(let q of list){let x=cx+q.x*t,y=cy+q.y*t,id=kind==='player'?q.slot:q.id,sel=moveSelection?.entity===kind&&moveSelection.id===id,r=Math.max(7,t*.31);if(kind==='player'&&q.dead)continue;ctx.fillStyle=kind==='player'?'#315c8c':'#952f36';ctx.strokeStyle=sel?'#fff4a5':kind==='player'?'#a5d6ff':'#ff9d95';ctx.lineWidth=sel?3:1.5;ctx.beginPath();ctx.arc(x,y,r,0,Math.PI*2);ctx.fill();ctx.stroke();ctx.fillStyle='#fff';ctx.fillText(kind==='player'?String(id+1):'M'+(id+1),x,y)}
 if(moveSelection){let q=adminEntity(moveSelection);if(status)status.textContent=(moveSelection.entity==='player'?q?.name:'MONSTER '+(moveSelection.id+1))+' · 목적지 선택';if(movePointer?.drag){let c=adminCell(movePointer.pos);if(c){ctx.fillStyle=c.valid?'#84dca260':'#e3515166';ctx.fillRect(cx+c.x*t,cy+c.y*t,t,t);ctx.strokeStyle=c.valid?'#a8ffbb':'#ff706d';ctx.lineWidth=2;ctx.strokeRect(cx+c.x*t,cy+c.y*t,t,t)}}}
 if(raidMode&&raidHover){let n=S.world.grid.length,h=['left','right'].includes(raidDirection),lane=h?raidHover.y:raidHover.x;if(lane>=1&&lane<n-1)drawRaidBand({direction:raidDirection,lane:lane+.5,half_width:.9},n,t,cx,cy,.32)}
 let rstatus=$('#raidStatus');if(rstatus)rstatus.textContent=S.raid?(S.raid.warning>0?'경고 '+Math.ceil(S.raid.warning)+'초':'돌진 중'):raidMode?'공격할 줄 선택':'대기 중';
 ctx.restore();
}
function oniArt(c,phase){humanModel({x:0,y:0,angle:Math.PI/2,kind:'oni',speed:18},39,1,true,c,phase*40)}
function raidNow(now){let a=S.raid;if(!a)return null;let age=Math.max(0,(now-snapshotAt)/1000),warning=Math.max(0,a.warning-age),travel=Math.max(0,age-a.warning),progress=a.warning>0?-1.5+travel*a.speed:a.progress+age*a.speed;return progress>=32.5?null:{...a,warning,progress:Math.min(32.5,progress)}}
function drawRaidBand(a,n,t,cx,cy,alpha){
 let h=['left','right'].includes(a.direction),v=a.lane,half=a.half_width,xx=h?cx:cx+(v-half)*t,yy=h?cy+(v-half)*t:cy,ww=h?n*t:2*half*t,hh=h?2*half*t:n*t;
 ctx.save();ctx.fillStyle='rgba(240,37,42,'+alpha+')';ctx.fillRect(xx,yy,ww,hh);ctx.strokeStyle='#ff6458';ctx.lineWidth=2;ctx.setLineDash([8,5]);ctx.strokeRect(xx,yy,ww,hh);ctx.setLineDash([]);ctx.font='bold '+Math.max(12,t*.45)+'px monospace';ctx.textAlign='center';ctx.textBaseline='middle';ctx.fillStyle='#ffb8a5';let arrow={right:'→',left:'←',up:'↑',down:'↓'}[a.direction];for(let k=1;k<n;k+=2){let x=h?cx+(k+.5)*t:cx+v*t,y=h?cy+v*t:cy+(k+.5)*t;ctx.fillText(arrow,x,y)}ctx.restore()
}
const ONI_RUSH_AUDIO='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';
let oniBuffer=null,oniLoading=null,oniSource=null,oniGain=null,oniId=null;
function loadOniAudio(){if(!audioCtx)return Promise.resolve(null);if(oniBuffer)return Promise.resolve(oniBuffer);if(!oniLoading){let raw=Uint8Array.from(atob(ONI_RUSH_AUDIO),c=>c.charCodeAt(0));oniLoading=audioCtx.decodeAudioData(raw.buffer).then(b=>oniBuffer=b).catch(()=>null)}return oniLoading}
function stopOniAudio(){if(oniSource){try{oniSource.stop()}catch(e){}oniSource.disconnect();oniSource=null}if(oniGain){oniGain.disconnect();oniGain=null}oniId=null}
function updateOniAudio(a){if(!a||a.warning>0||muted||!audioCtx||audioCtx.state!=='running'){stopOniAudio();return}if(oniId===a.id&&oniSource)return;stopOniAudio();if(!oniBuffer){loadOniAudio();return}let src=audioCtx.createBufferSource(),gain=audioCtx.createGain();src.buffer=oniBuffer;src.loop=true;gain.gain.value=.65;src.connect(gain).connect(audioCtx.destination);oniSource=src;oniGain=gain;oniId=a.id;let elapsed=Math.max(0,(a.progress+1.5)/a.speed),remaining=Math.max(0,(32.5-a.progress)/a.speed);if(!remaining){stopOniAudio();return}src.start(0,elapsed%oniBuffer.duration);src.stop(audioCtx.currentTime+remaining);src.onended=()=>{if(oniSource===src){src.disconnect();gain.disconnect();oniSource=null;oniGain=null;oniId=null}}}
const ONI_SIREN_AUDIO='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';
let sirenBuffer=null,sirenLoading=null,sirenSource=null,sirenGain=null,sirenId=null;
function loadSirenAudio(){if(!audioCtx)return Promise.resolve(null);if(sirenBuffer)return Promise.resolve(sirenBuffer);if(!sirenLoading){let raw=Uint8Array.from(atob(ONI_SIREN_AUDIO),c=>c.charCodeAt(0));sirenLoading=audioCtx.decodeAudioData(raw.buffer).then(b=>sirenBuffer=b).catch(()=>null)}return sirenLoading}
function stopSirenAudio(){if(sirenSource){try{sirenSource.stop()}catch(e){}sirenSource.disconnect();sirenSource=null}if(sirenGain){sirenGain.disconnect();sirenGain=null}sirenId=null}
function updateSirenAudio(a){if(!a||muted||!audioCtx||audioCtx.state!=='running'){stopSirenAudio();return}if(sirenId===a.id&&sirenSource)return;stopSirenAudio();if(!sirenBuffer){loadSirenAudio();return}let warning=Math.max(0,a.warning),elapsed=warning>0?Math.max(0,3-warning):3+Math.max(0,(a.progress+1.5)/a.speed),remaining=warning+Math.max(0,(32.5-a.progress)/a.speed);if(remaining<=0)return;let src=audioCtx.createBufferSource(),gain=audioCtx.createGain();src.buffer=sirenBuffer;src.loop=true;gain.gain.value=.52;src.connect(gain).connect(audioCtx.destination);sirenSource=src;sirenGain=gain;sirenId=a.id;src.start(0,elapsed%sirenBuffer.duration);src.stop(audioCtx.currentTime+remaining);src.onended=()=>{if(sirenSource===src){src.disconnect();gain.disconnect();sirenSource=null;sirenGain=null;sirenId=null}}}
function updateRaidAudio(a){updateSirenAudio(a);updateOniAudio(a)}
function drawRaid(w,t,cx,cy,now,me){
 let a=raidNow(now);if(!a)return;let n=w.grid.length,h=['right','left'].includes(a.direction),rev=['up','left'].includes(a.direction),pos=rev?n-a.progress:a.progress,ax=h?pos:a.lane,ay=h?a.lane:pos;
 drawRaidBand(a,n,t,cx,cy,a.warning>0?.18+.1*Math.sin(now*.012)**2:.12);
 if(a.warning<=0){
  // A moving breach is rendered only at the charging creature. The authoritative
  // maze remains intact, so restoration cannot trap players or undo a mined wall.
  ctx.save();ctx.translate(cx,cy);let e=environment(w.theme);
  for(let k=Math.max(1,Math.floor(pos-2));k<=Math.min(n-2,Math.floor(pos+2));k++){
   let x=h?k:Math.floor(a.lane),y=h?Math.floor(a.lane):k,d=(rev?-1:1)*(pos-(k+.5));
   if(w.grid[y]?.[x]!==1||d<-.55||d>1.8)continue;
   if(!me||me.lights_on||Math.hypot(x+.5-me.x,y+.5-me.y)<sightRadius(me)+.25){ctx.fillStyle='#100d1e';ctx.fillRect(x*t,y*t,t,t);ctx.drawImage(pixelTile(e,false,(x+y)%8),x*t,y*t,t,t);ctx.fillStyle='#4f387b77';ctx.fillRect(x*t,y*t,t,t);for(let j=0;j<9;j++){let q=(j*7+x*13+y*19)%17/17,r=(j*11+y*7)%19/19;ctx.fillStyle=e.wall[j%4];let z=t*(.07+q*.12);ctx.fillRect((x+q+(h?-d*.18:0))*t,(y+r+(!h?-d*.18:0))*t,z,z)}}
  }
  ctx.save();ctx.translate(ax*t,ay*t);let ang={right:0,left:Math.PI,down:Math.PI/2,up:-Math.PI/2}[a.direction];ctx.save();ctx.rotate(ang);for(let j=0;j<12;j++){let l=(1+j*.11)*t,x=-l-(now*.06+j*19)%(t*1.5),y=(j%6-2.5)*t*.22;ctx.strokeStyle=j%2?'#a2a5f380':'#5744dba0';ctx.lineWidth=1.4;ctx.beginPath();ctx.moveTo(x,y);ctx.lineTo(x-t*.65,y);ctx.stroke()}ctx.restore();ctx.restore();if(!me||me.lights_on||Math.hypot(ax-me.x,ay-me.y)<=sightRadius(me)+.8)human({x:ax,y:ay,angle:ang,kind:'oni',speed:18},t,1,true);ctx.restore()
 }
 if(me){let danger=Math.abs((h?me.y:me.x)-a.lane)<=a.half_width+.18;ctx.save();ctx.strokeStyle=danger?'#ff554b':'#9f3839';ctx.lineWidth=danger?5:2;ctx.strokeRect(2,2,W-4,H-4);ctx.fillStyle='#19090ce8';ctx.fillRect(W/2-110,108,220,69);ctx.strokeStyle='#ee6258';ctx.strokeRect(W/2-110,108,220,69);ctx.fillStyle='#ffae9c';ctx.font='bold 12px monospace';ctx.textAlign='center';ctx.fillText(danger?'DANGER · GET OUT OF THE LINE':'ONI RUSH · '+({right:'→',left:'←',down:'↓',up:'↑'}[a.direction]),W/2,126);ctx.font='bold 30px monospace';ctx.fillStyle='#fff0dc';ctx.fillText(a.warning>0?String(Math.ceil(a.warning)):'RUN!',W/2,160);ctx.restore()}

}
function respawnSpotlightAge(p,now){if(!p||p.dead)return Infinity;if(practice&&Number.isFinite(p.respawnAt))return Math.max(0,(now-p.respawnAt)/1000);if(p.event?.kind==='respawn')return Math.max(0,(p.event.age||0)+Math.max(0,(now-snapshotAt)/1000));return Infinity}
function drawRespawnSpotlight(p,t,now){let u=respawnSpotlightAge(p,now);if(u>=1)return;let x=p.x*t,y=p.y*t,alpha=Math.min(1,(1-u)*3),pulse=Math.min(1,u*12);ctx.save();ctx.globalAlpha=alpha;let halo=ctx.createRadialGradient(x,y,0,x,y,t*1.25);halo.addColorStop(0,'#fff8ccaa');halo.addColorStop(.35,'#ffe5a466');halo.addColorStop(1,'#fff6cd00');ctx.fillStyle=halo;ctx.fillRect(x-t*1.25,y-t*1.25,t*2.5,t*2.5);let beam=ctx.createLinearGradient(x,y-t*3,x,y+t*.25);beam.addColorStop(0,'#fff9da00');beam.addColorStop(.4,'#fff5bf66');beam.addColorStop(1,'#fffbe6dd');ctx.fillStyle=beam;ctx.beginPath();ctx.moveTo(x-t*.21,y-t*3);ctx.lineTo(x+t*.21,y-t*3);ctx.lineTo(x+t*.66,y+t*.25);ctx.lineTo(x-t*.66,y+t*.25);ctx.closePath();ctx.fill();ctx.strokeStyle='#ffe9a4';ctx.lineWidth=Math.max(1,t*.025);ctx.beginPath();ctx.ellipse(x,y+t*.12,t*(.35+.66*u),t*(.14+.27*u),0,0,Math.PI*2);ctx.stroke();for(let i=0;i<16;i++){let a=i*2.399963+u*1.6,r=t*(.23+.7*u)*( .55+(i%5)*.11),px=x+Math.cos(a)*r,py=y+Math.sin(a)*r*.45-t*(.12+u*(.3+(i%4)*.19));ctx.globalAlpha=alpha*pulse*(.55+(i%3)*.2);ctx.fillStyle=i%3===0?'#fffef0':'#ffe09b';let z=Math.max(1,t*(.035+(i%3)*.012));ctx.fillRect(px-z/2,py-z/2,z,z)}ctx.restore()}
function drawPlayerScene(w,me,t,cx,cy,now,mobs,players,moving){ ctx.save();ctx.translate(cx,cy);if(me&&!me.lights_on){polyLight(w.grid,me,t,false)}floorMap(w,t);objects(w,t,mobs,players,me);if(me&&!me.lights_on){let x=me.x*t,y=me.y*t,g=ctx.createRadialGradient(x,y,t*.4,x,y,t*sightRadius(me));g.addColorStop(0,environment(w.theme).light+'30');g.addColorStop(.45,environment(w.theme).fog+'19');g.addColorStop(1,'#000c');ctx.fillStyle=g;ctx.fillRect(x-t*12,y-t*12,t*24,t*24);}ctx.restore();if(me&&!me.lights_on){ctx.save();ctx.translate(cx,cy);polyLight(w.grid,me,t,true);clipWallCells(w.grid,me,t);floorMap(w,t);drawBreaking(me,w,t,now);ctx.restore()}else if(me){ctx.save();ctx.translate(cx,cy);drawBreaking(me,w,t,now);ctx.restore()}ctx.save();ctx.translate(cx,cy);if(me&&!me.lights_on)polyLight(w.grid,me,t,false);drawPickups(w,t,me,now);ctx.restore();if(me){ctx.save();ctx.translate(cx,cy);if(!me.dead){drawRespawnSpotlight(me,t,now);human(me,t,me.breaking?0:(moving?1:0))}ctx.restore();if(me.sprint>0&&!me.dead){ctx.save();ctx.strokeStyle='#f5d3a138';ctx.lineWidth=2;for(let i=0;i<10;i++){let a=i*Math.PI/5+now*.001,r=Math.min(W,H)*.34;ctx.beginPath();ctx.moveTo(W/2+Math.cos(a)*r,H/2+Math.sin(a)*r);ctx.lineTo(W/2+Math.cos(a)*(r+30),H/2+Math.sin(a)*(r+30));ctx.stroke()}ctx.restore()}}
}
let lastHudRefresh=0;
function frame(now){updateAmbientAudio(!!practice||S.phase==='running'&&connected&&!(S.countdown>0)&&(role==='screen'||role==='admin'&&authed||role==='player'&&S.me?.team===S.active));updateRaidAudio(!practice&&S.phase==='running'&&connected&&(role==='screen'||role==='admin'&&authed||role==='player'&&S.me?.team===S.active)?raidNow(now):null);let elapsed=Math.max(0,(now-last)/1000),dt=Math.min(.05,elapsed);last=now;if(cdGoUntil&&now>=cdGoUntil)updateCountdown();if(role==='screen'){ctx.clearRect(0,0,W,H);ctx.fillStyle='#030707';ctx.fillRect(0,0,W,H);drawBroadcast(now);$('#clock').textContent=S.countdown>0?'START IN '+Math.ceil(S.countdown):fmt(S.elapsed||0);requestAnimationFrame(frame);return}if(practice){practiceStep(dt,elapsed);if(practice&&now-lastHudRefresh>=100){updateUI();lastHudRefresh=now}}let w=practice?.world||S.world,me=practice?.me||(role==='player'&&S.me?.team===S.active&&w?smoothEntity(livePlayer(),'me',now,w.grid):null),playing=!!practice||S.phase==='running';let spec=role!=='player'&&playing&&w;ctx.clearRect(0,0,W,H);ctx.fillStyle='#020404';ctx.fillRect(0,0,W,H);
 if(w&&playing&&(me||spec)){let t=spec?Math.min((W-(role!=='player'&&W>700?350:20))/w.grid.length,(H-90)/w.grid.length):Math.min(72,Math.max(42,Math.min(W,H)/8.5))*(me?.light>0?.67:1);let cx=spec?(W-(role!=='player'&&W>700?350:0)-t*w.grid.length)/2:W/2-me.x*t,cy=spec?(H-t*w.grid.length)/2+20:H/2-me.y*t;
 if(me){if(!cam||cam.t!==t||lastWorld!==w.theme||Math.hypot(cam.x-cx,cam.y-cy)>t*4)cam={x:cx,y:cy,t};else{cam.x+=(cx-cam.x)*Math.min(1,dt*15);cam.y+=(cy-cam.y)*Math.min(1,dt*15)}cx=cam.x;cy=cam.y;if(now<shoveShakeUntil){let a=(shoveShakeUntil-now)/320*8;cx+=Math.sin(now*.11)*a;cy+=Math.cos(now*.09)*a}lastWorld=w.theme}
 drawPlayerScene(w,me,t,cx,cy,now,practice?.mobs||(S.mobs||[]).map(q=>spec?q:smoothEntity(q,'mobs'+q.id,now,w.grid)),spec?S.players||[]:practice?(practice.ally&&!practice.ally.dead?[practice.ally]:[]):(S.nearby||[]).map(q=>smoothEntity(q,'nearby'+q.slot,now,w.grid)),Math.hypot(...input())>.1);if(me){let enemies=practice?.mobs||S.mobs||[];let nearest=enemies.reduce((d,m)=>Math.min(d,Math.hypot(m.x-me.x,m.y-me.y)),Infinity);monsterProximity(nearest,!!me.dead||(!practice&&(!connected||S.countdown>0)));let [x,y]=input();if(!me.dead&&Math.hypot(x,y)>.15&&now-lastFoot>(me.sprint>0?185:320)){sound('foot');lastFoot=now}}if(me&&me.overview>0&&!me.dead)mapReveal(w,me,t,cx,cy,now,practice?practice.mobs:(S.mobs||[]).map(q=>smoothEntity(q,'mobs'+q.id,now,w.grid)));if(me){if(!practice&&now-lastHudRefresh>=100){updateUI();lastHudRefresh=now}let ct=t,xx=cx,yy=cy;if(me.overview>0){let n=w.grid.length,full=Math.max(3,Math.min((W-24)/n,(H-230)/n)),p=Math.max(0,Math.min(1,(5-me.overview)/.32,me.overview/.35)),e=p*p*(3-2*p);ct=t+(full-t)*e;xx=cx+((W-full*n)/2-cx)*e;yy=cy+((H-full*n)/2-cy-10)*e}if(!practice)drawRaid(w,ct,xx,yy,now,me);drawCalls(me,ct,xx,yy,now)}if(spec){if(role==='admin'&&authed){drawRaid(w,t,cx,cy,now,null);drawAdminHandles(t,cx,cy)}stopMonsterAudio();ctx.fillStyle='#b1b7a8';ctx.font='16px monospace';ctx.textAlign='left';ctx.fillText(w.theme+' · '+environment(w.theme).label+' / '+names[S.active],18,72)}
 }else{adminMap=null;stopMonsterAudio();backdrop()}
 let clockText=!practice&&S.countdown>0?'START IN '+Math.ceil(S.countdown):fmt(practice?(now-practice.start)/1000:S.elapsed||0);if($('#clock').textContent!==clockText)$('#clock').textContent=clockText;requestAnimationFrame(frame)}
connect();updateUI();requestAnimationFrame(frame);
</script></body></html>"""

@lru_cache(maxsize=1)
def ambient_audio_bytes():
    return base64.b64decode((Path(__file__).resolve().parent/'audio'/'ambient.mp3.b64').read_text().strip(),validate=True)
async def ambient_audio(req):
    return web.Response(body=ambient_audio_bytes(),content_type='audio/mpeg',headers={'Cache-Control':'public, max-age=86400'})
@lru_cache(maxsize=1)
def victory_audio_bytes():
    return base64.b64decode((Path(__file__).resolve().parent/'audio'/'victory.mp3.b64').read_text().strip(),validate=True)
async def victory_audio(req):
    return web.Response(body=victory_audio_bytes(),content_type='audio/mpeg',headers={'Cache-Control':'public, max-age=86400'})
@lru_cache(maxsize=1)
def respawn_audio_bytes():
    return base64.b64decode((Path(__file__).resolve().parent/'audio'/'respawn.mp3.b64').read_text().strip(),validate=True)
async def respawn_audio(req):
    return web.Response(body=respawn_audio_bytes(),content_type='audio/mpeg',headers={'Cache-Control':'public, max-age=86400'})
@lru_cache(maxsize=1)
def monster_whisper_bytes():
    return base64.b64decode((Path(__file__).resolve().parent/'audio'/'monster-whisper.mp3.b64').read_text().strip(),validate=True)
async def monster_whisper_audio(req):
    return web.Response(body=monster_whisper_bytes(),content_type='audio/mpeg',headers={'Cache-Control':'public, max-age=86400'})
@lru_cache(maxsize=1)
def wall_break_bytes():
    return base64.b64decode((Path(__file__).resolve().parent/'audio'/'wall-break.mp3.b64').read_text().strip(),validate=True)
async def wall_break_audio(req):
    return web.Response(body=wall_break_bytes(),content_type='audio/mpeg',headers={'Cache-Control':'public, max-age=86400'})
@lru_cache(maxsize=1)
def team_call_bytes():
    return base64.b64decode((Path(__file__).resolve().parent/'audio'/'team-call.mp3.b64').read_text().strip(),validate=True)
async def team_call_audio(req):
    return web.Response(body=team_call_bytes(),content_type='audio/mpeg',headers={'Cache-Control':'public, max-age=86400'})
@lru_cache(maxsize=1)
def push_audio_bytes():
    return base64.b64decode((Path(__file__).resolve().parent/'audio'/'push.mp3.b64').read_text().strip(),validate=True)
async def push_audio(req):
    return web.Response(body=push_audio_bytes(),content_type='audio/mpeg',headers={'Cache-Control':'public, max-age=86400'})
@lru_cache(maxsize=1)
def monster_footsteps_bytes():
    return base64.b64decode((Path(__file__).resolve().parent/'audio'/'monster-footsteps.mp3.b64').read_text().strip(),validate=True)
async def monster_footsteps_audio(req):
    return web.Response(body=monster_footsteps_bytes(),content_type='audio/mpeg',headers={'Cache-Control':'public, max-age=86400'})
async def index(req):return web.Response(text=HTML,content_type='text/html',headers={'Cache-Control':'no-store, max-age=0'})
async def health(req):return web.json_response({'ok':True,'version':'2.27.1','maps':5,'capacity':70})
async def qr(req):
    url=os.getenv('PUBLIC_URL') or ('https://'+req.host if req.headers.get('X-Forwarded-Proto')=='https' else ('http://'+req.host))
    im=qrcode.make(url);b=io.BytesIO();im.save(b,format='PNG');return web.Response(body=b.getvalue(),content_type='image/png')
async def practice(req):
    try:i=int(req.query.get('map','0'))
    except ValueError:i=0
    if not 0<=i<5:i=0
    return web.json_response(clone(PRACTICE_MAPS[i]),headers={'Cache-Control':'no-store'})
async def ws(req):
    a=req.app['arena'];sock=web.WebSocketResponse(heartbeat=25,max_msg_size=4096);await sock.prepare(req)
    role=None;pid=None
    try:
        async for msg in sock:
            if msg.type!=web.WSMsgType.TEXT:continue
            try:
                m=json.loads(msg.data);kind=m.get('type')
                if kind=='hello':
                    if role is not None:raise ValueError('Already authenticated')
                    r=m.get('role','player')
                    if r=='admin' and (not os.getenv('MAZE_PIN') or not secrets.compare_digest(str(m.get('pin','')),os.getenv('MAZE_PIN'))):
                        await sock.send_json({'type':'error','message':'Invalid operator PIN','auth':True});continue
                    role=r if r in ('admin','screen') else 'player'
                    if role=='player' and m.get('token') in a.players and not a.players[m['token']]['cpu']:
                        pid=m['token'];a.players[pid]['online']=True
                    a.sockets[sock]=(role,pid);await sock.send_json({'type':'state','data':a.snapshot(role,pid)})
                elif role=='player' and kind=='join':
                    if pid in a.players:raise ValueError('Already joined')
                    name=str(m.get('name','')).strip();t=int(m.get('team',-1))
                    if not name or not 0<=t<10:raise ValueError('Invalid name or team')
                    pid=a.new(name,t);a.players[pid]['online']=True;a.sockets[sock]=(role,pid);await sock.send_json({'type':'joined','token':pid})
                elif role=='player' and kind=='leave' and pid in a.players:
                    p=a.players[pid];a.remove(p['team'],p['slot']);pid=None;a.sockets[sock]=(role,None);await sock.send_json({'type':'left'})
                elif role=='player' and kind=='push' and pid in a.players:
                    if not a.push(pid,int(m.get('slot',-1))):await sock.send_json({'type':'push_denied'})
                elif role=='player' and kind=='sprint' and pid in a.players:
                    if not a.sprint(pid):await sock.send_json({'type':'sprint_denied'})
                elif role=='player' and kind=='break' and pid in a.players:
                    if not a.break_wall(pid):await sock.send_json({'type':'break_denied'})
                elif role=='player' and kind=='call' and pid in a.players:
                    if a.call(pid):await sock.send_json({'type':'call_ack'})
                    else:await sock.send_json({'type':'call_denied'})
                elif role=='player' and kind=='move' and pid in a.players:
                    p=a.players[pid];x=float(m.get('x',0));y=float(m.get('y',0))
                    if a.phase=='running' and p['team']==a.active and time.monotonic()>=a.start and math.isfinite(x) and math.isfinite(y):p.update(dx=max(-1,min(1,x)),dy=max(-1,min(1,y)),last=time.monotonic())
                elif role=='admin':
                    t=int(m.get('team',-1)) if m.get('team') is not None else -1
                    if kind in ('cpu','fill','remove','start') and not 0<=t<10:raise ValueError('Invalid team')
                    if kind=='cpu':a.new('CPU '+str(a.counts(t)+1),t,True)
                    elif kind=='fill':a.fill(t)
                    elif kind=='remove':a.remove(t,int(m.get('slot',-1)))
                    elif kind=='start':a.begin(t,map_index=m.get('map'))
                    elif kind=='raid':
                        a.launch_raid(m.get('round_id'),m.get('direction'),m.get('lane'))
                        await sock.send_json({'type':'raid_ack'})
                    elif kind=='relocate':
                        x,y=a.relocate(m.get('round_id'),m.get('entity'),int(m.get('id',-1)),float(m.get('x')),float(m.get('y')))
                        await sock.send_json({'type':'relocate_ack','x':x,'y':y})
                    elif kind=='lights':a.set_lights(m.get('on'))
                    elif kind=='broadcast':a.set_broadcast(m.get('mode'),int(m['slot']) if m.get('slot') is not None else None)
                    elif kind=='stop':a.finish()
                    elif kind=='lobby':a.lobby()
                    elif kind=='reset':a.reset()
            except (ValueError,TypeError,KeyError,AttributeError) as e:await sock.send_json({'type':'error','message':str(e)})
    finally:
        a.sockets.pop(sock,None)
        if pid in a.players and not any(v[1]==pid for v in a.sockets.values()):a.players[pid]['online']=False;a.players[pid]['dx']=a.players[pid]['dy']=0
    return sock
async def loop(app):
    a=app['arena'];last=time.monotonic();n=0
    while True:
        await asyncio.sleep(.05);now=time.monotonic();a.step(min(.1,now-last));last=now;n+=1
        if n%2==0:
            async def push(sock,role,pid):
                try:await asyncio.wait_for(sock.send_json({'type':'state','data':a.snapshot(role,pid)}),.3)
                except Exception:
                    a.sockets.pop(sock,None)
                    if pid in a.players and not any(v[1]==pid for v in a.sockets.values()):a.players[pid].update(online=False,dx=0,dy=0)
                    try:await sock.close()
                    except Exception:pass
            await asyncio.gather(*(push(s,r,p) for s,(r,p) in list(a.sockets.items())))
async def lifecycle(app):
    task=asyncio.create_task(loop(app));yield;task.cancel()
    try:await task
    except asyncio.CancelledError:pass
def app():
    a=web.Application();a['arena']=Arena();a.add_routes([web.get('/',index),web.get('/audio/ambient.mp3',ambient_audio),web.get('/audio/victory.mp3',victory_audio),web.get('/audio/respawn.mp3',respawn_audio),web.get('/audio/monster-whisper.mp3',monster_whisper_audio),web.get('/audio/monster-footsteps.mp3',monster_footsteps_audio),web.get('/audio/wall-break.mp3',wall_break_audio),web.get('/audio/team-call.mp3',team_call_audio),web.get('/audio/push.mp3',push_audio),web.get('/health',health),web.get('/qr',qr),web.get('/practice',practice),web.get('/ws',ws)]);a.cleanup_ctx.append(lifecycle);return a
async def test():
    from aiohttp.test_utils import TestServer,TestClient
    os.environ['MAZE_PIN']='test-pin'
    assert len(ambient_audio_bytes())==242756 and ambient_audio_bytes().startswith(b'ID3')
    print('PASS: full ambient MP3 asset available')
    assert len(victory_audio_bytes())==53036 and victory_audio_bytes().startswith(b'ID3')
    print('PASS: full victory MP3 asset available')
    assert len(respawn_audio_bytes())==6495 and respawn_audio_bytes().startswith(b'ID3')
    print('PASS: one-second respawn MP3 asset available')
    assert len(monster_whisper_bytes())==26300 and monster_whisper_bytes().startswith(b'ID3')
    print('PASS: replacement monster whisper MP3 available')
    assert len(monster_footsteps_bytes())==30908 and monster_footsteps_bytes().startswith(b'ID3')
    print('PASS: amplified monster footsteps MP3 available')
    assert len(wall_break_bytes())==12836 and wall_break_bytes().startswith(b'ID3')
    print('PASS: wall-break MP3 asset available')
    assert len(team_call_bytes())==5876 and team_call_bytes().startswith(b'ID3')
    print('PASS: team-call MP3 asset available')
    assert len(push_audio_bytes())==3980 and push_audio_bytes().startswith(b'ID3')
    print('PASS: push MP3 asset available')
    partial=Arena()
    for t,n in [(0,3),(1,1)]:
        for i in range(n):partial.new('Human '+str(i),t)
    for _ in range(30):
        t=_%2;prior=partial.last_map;previous=partial.assignment[t]
        partial.begin(t,countdown=0)
        assert partial.assignment[t] not in (prior,previous) and partial.world['theme']==THEMES[partial.assignment[t]]
        assert partial.counts(t)==(3 if t==0 else 1) and not any(p['cpu'] for p in partial.players.values())
        partial.finish()
    for i in range(len(MAPS)):
        partial.begin(0,countdown=0,map_index=i)
        assert partial.assignment[0]==i and partial.world['theme']==THEMES[i]
        partial.finish()
    partial.begin(0,countdown=0,map_index=4);assert partial.last_map==4;partial.finish()
    for invalid in [-1,5,'2',True]:
        try:partial.begin(0,map_index=invalid)
        except ValueError:pass
        else:raise AssertionError('Invalid map accepted')
    try:partial.begin(2)
    except ValueError:pass
    else:raise AssertionError('Empty team started')
    partial.reset();assert partial.last_map is None and all(x is None for x in partial.assignment)
    print('PASS: CPU-free partial teams, random maps exclude previous round and team map, manual selection, invalid/empty rejection')
    reveal=Arena();rid=reveal.new('Reveal',0);other=reveal.new('Other',0);reveal.fill(0);reveal.begin(0,countdown=0)
    rp=reveal.players[rid];op=reveal.players[other];rp.update(x=1.5,y=1.5);op.update(x=1.5,y=1.5)
    reveal.mobs=[{'id':0,'x':29.5,'y':29.5,'angle':0,'kind':'doctor'},{'id':1,'x':2.5,'y':1.5,'angle':0,'kind':'doctor'}]
    assert len(reveal.snapshot('player',rid)['mobs'])==1
    rp['overview']=time.monotonic()+5
    assert len(reveal.snapshot('player',rid)['mobs'])==2 and len(reveal.snapshot('player',other)['mobs'])==1
    reveal.mobs[0].update(x=28.5,angle=math.pi)
    visible=reveal.snapshot('player',rid)['mobs'][0]
    assert visible['x']==28.5 and visible['angle']==math.pi
    rp['overview']=time.monotonic()-1
    assert len(reveal.snapshot('player',rid)['mobs'])==1
    rp['overview']=time.monotonic()+5;rp['dead_until']=time.monotonic()+3
    assert len(reveal.snapshot('player',rid)['mobs'])==1
    print('PASS: live full-map monster reveal limited to the living item owner and expires correctly')
    assert len({tuple(w['exit']) for w in MAPS+PRACTICE_MAPS})==10
    for w in MAPS+PRACTICE_MAPS:
        g=w['grid'];d=distances(g,tuple(map(int,w['exit'])))
        assert all(d[tuple(map(int,p))]>=24 for p in w['starts'])
        assert all(abs(p[0]-q[0])+abs(p[1]-q[1])>=7 for j,p in enumerate(w['starts']) for q in w['starts'][j+1:])
        assert all(tuple(map(int,p)) in d for p in w['starts'])
        assert len({tuple(p) for p in w['starts']})==7
        assert len(w['items'])==32 and len({(i['x'],i['y']) for i in w['items']})==32
        assert all(any(line_of_sight(g,{'x':p[0],'y':p[1]},i,PLAYER_VISION) for i in w['items']) for p in w['starts'])
    print('PASS: ten distinct exit coordinates, seven separated reachable starting positions per maze')
    for mi in range(5):
        a=Arena();pid=a.new('Collector',0);a.fill(0);a.begin(0,countdown=0,map_index=mi)
        p=a.players[pid];ps=[q for q in a.players.values() if q['team']==0]
        original=a.world['items'].pop();now=time.monotonic();a.item_queue.append((now+5,original['x'],original['y']))
        a.respawn_items(now+4.99,ps);assert len(a.world['items'])==31
        a.respawn_items(now+5,ps);assert len(a.world['items'])==32 and not a.item_queue
        it=a.world['items'][-1];assert math.hypot(it['x']-original['x'],it['y']-original['y'])>=2 and a.world['grid'][int(it['y'])][int(it['x'])]==0
        assert all(math.hypot(it['x']-q['x'],it['y']-q['y'])>=2.5 for q in ps)
        assert all(not line_of_sight(a.world['grid'],q,it,PLAYER_VISION) for q in ps)
        assert len({(it['x'],it['y']) for it in a.world['items']})==32
        for _ in range(4):
            it=a.world['items'].pop();a.item_queue.append((now+10,it['x'],it['y']))
        a.respawn_items(now+10,ps);assert len(a.world['items'])==32 and not a.item_queue
        a.item_queue.append((now+30,1.5,1.5));a.finish();assert not a.item_queue
        a.begin(0,countdown=0);assert len(a.world['items'])==32 and not a.item_queue
    print('PASS: five-second pickup respawn, safe randomized cells, simultaneous respawn, 32 cap and round cleanup on all five maps')
    unit=Arena(); ids=[unit.new('Test '+str(i),0) for i in range(7)]
    try:unit.new('Overflow',0);raise AssertionError('Team cap')
    except ValueError:pass
    for w in MAPS+PRACTICE_MAPS:
        assert len(w['items'])==32 and all(it['kind'] in GOOD_ITEM_TYPES+TRAP_ITEM_TYPES for it in w['items'])
        assert len({(it['x'],it['y']) for it in w['items']})==32
    sample_rng=random.Random(20261214);rolls=[roll_item_kind(sample_rng) for _ in range(100000)]
    good=sum(k in GOOD_ITEM_TYPES for k in rolls)
    assert abs(good/len(rolls)-.51)<.01 and sum(k in TRAP_ITEM_TYPES for k in rolls)==len(rolls)-good
    print('PASS: independent 51% good / 49% trap probability over 100,000 pickup rolls')
    for trap in TRAP_ITEM_TYPES:
        gr=Arena();gid=gr.new('Recipient',0);tid=gr.new('Collector',0);gr.fill(0);gr.begin(0,countdown=0)
        gp,tp=gr.players[gid],gr.players[tid];gr.world['items']=[{'x':tp['x'],'y':tp['y'],'kind':trap}]
        gr.step(.05);assert len(gr.world['items'])==1 and gp['event'] is None and tp['event'] is None
        gr.start=time.monotonic()-5.1;gr.step(.05);assert not gr.world['items'] and (gp['event'] or tp['event']) and len(gr.item_queue)==1
    print('PASS: both trap types suppressed for first five seconds, normal activation afterward')
    tr=Arena();a=tr.new('Collector',0);b=tr.new('Mate 1',0);c=tr.new('Mate 2',0);d=tr.new('Other',1);tr.fill(0);tr.begin(0,countdown=0)
    pa,pb,pc,pd=[tr.players[i] for i in (a,b,c,d)]
    for q in (pa,pb,pc,pd):q['online']=True
    tr.loot_rng=random.Random(1234)
    for kind in TRAP_ITEM_TYPES:
        hits=[0,0,0]
        for _ in range(10000):
            target=tr.trigger_trap(pa,kind,list(tr.players.values()))
            assert target in (pa,pb,pc) and target['event']['kind']==('prank' if kind==4 else 'hands')
            hits[next(i for i,q in enumerate((pa,pb,pc)) if q is target)]+=1
        assert abs(hits[0]/10000-.5)<.025 and all(abs(v/10000-.25)<.025 for v in hits[1:])
    cpu=next(q for q in tr.players.values() if q['cpu']);assert all(tr.trigger_trap(cpu,4,list(tr.players.values())) is cpu for _ in range(100))
    pb['online']=False;pc['dead_until']=time.monotonic()+10
    assert all(tr.trigger_trap(pa,5,list(tr.players.values())) is pa for _ in range(100))
    assert 3 not in rolls and pd['event'] is None
    print('PASS: two trap types only, 50/50 self or random living online teammate, CPU isolation and no-target fallback')
    unit.begin(0,countdown=0);p=unit.players[ids[0]];p['x'],p['y']=unit.world['starts'][0];unit.world['items'].append({'x':p['x'],'y':p['y'],'kind':0});p['last']=time.monotonic();unit.step(.05);assert p['light']>time.monotonic()+13
    unit.world['items'].append({'x':p['x'],'y':p['y'],'kind':6});unit.step(.05);assert p['overview']>time.monotonic()+4 and unit.snapshot('player',ids[0])['me']['overview']>4
    p['immune']=0;p['shield']=time.monotonic()+5;unit.mobs=[{'x':p['x'],'y':p['y'],'angle':0}];unit.step(.05);assert not p['shield'] and p['deaths']==0
    p['immune']=0;unit.mobs=[{'x':p['x'],'y':p['y'],'angle':0}];unit.step(.05);assert p['deaths']==1 and p['dead_until']>time.monotonic() and p['overview']==0;old=(p['x'],p['y']);p['dx']=1;unit.step(.05);assert (p['x'],p['y'])==old
    p['dead_until']=time.monotonic()-.01;unit.step(.05);assert not p['dead_until'] and [p['x'],p['y']]==unit.world['starts'][0]
    unit.players[ids[0]]['online']=True;other=unit.new('Other team',1);assert unit.call(ids[0]);assert not unit.call(ids[0]);assert unit.snapshot('player',ids[0])['me']['call_cd']>19
    assert len(unit.snapshot('player',ids[1])['calls'])==1 and not unit.snapshot('player',ids[0])['calls'] and 'calls' not in unit.snapshot('player',other)
    unit.calls[0]['until']=time.monotonic()-1;assert not unit.snapshot('player',ids[1])['calls'];unit.players[ids[0]]['call_ready']=0;unit.players[ids[0]]['dead_until']=time.monotonic()+1;assert not unit.call(ids[0]);unit.players[ids[0]]['dead_until']=0;assert unit.call(ids[0]);
    unit.finish();assert unit.records[0]['seconds'] is None and not unit.calls
    replay=Arena();rid=replay.new('Replay',0);replay.fill(0);replay.fill(1);replay.begin(0,countdown=0);rp=replay.players[rid];roster=set(replay.players);first_round=replay.round_id;rp['deaths']=4;rp['blocks']=2;replay.finish(rp);assert replay.records[0]['deaths']==4
    replay.records[1]={'seconds':55,'winner':'Other','deaths':2};replay.begin(0);assert set(replay.players)==roster and replay.round_id!=first_round and replay.round_serial==2 and 0 not in replay.records and replay.records[1]['deaths']==2 and rp['deaths']==0 and rp['blocks']==0 and replay.snapshot('player',rid)['countdown']>4.8
    replay.finish();replay.begin(0,countdown=0);replay.finish(rp);assert replay.records[0]['seconds'] is not None and replay.records[0]['deaths']==0
    print('PASS: replay cleared or DNF team, same roster, reset round effects, preserve other teams records')
    br=Arena();bid=br.new('Miner',0);br.fill(0);br.begin(0,countdown=0);bp=br.players[bid];bp['online']=True
    bp['x'],bp['y']=br.world['starts'][0];br.world['items'].append({'x':bp['x'],'y':bp['y'],'kind':7});br.step(.05);assert bp['blocks']==1
    g=br.world['grid'];target=next((x,y,dx,dy) for y in range(2,N-2) for x in range(2,N-2) if not g[y][x] for dx,dy in DIR if g[y+dy][x+dx]);x,y,dx,dy=target;bp.update(x=x+.5,y=y+.5,angle=math.atan2(dy,dx));before=sum(map(sum,g));assert br.break_wall(bid) and not br.break_wall(bid);br.step(.05);assert g[y+dy][x+dx]==1;bp['breaking']['until']=time.monotonic()-1;br.step(.05);assert sum(map(sum,g))==before-1 and not g[y+dy][x+dx] and bp['blocks']==0 and not br.break_wall(bid)
    assert br.snapshot('player',bid)['world']['grid'][y+dy][x+dx]==0
    bp.update(x=1.5,y=1.5,angle=math.pi,blocks=1);assert not br.break_wall(bid) and g[1][0]==1
    print('PASS: wall-break item, one block only, shared collision grid, timed action and protected outer boundary')
    chase=Arena();cid=chase.new('Runner',0);chase.fill(0);chase.begin(0,countdown=0);cp=chase.players[cid];cp['online']=True
    assert not chase.sprint(cid);cp['threat']=True;assert chase.sprint(cid) and cp['sprint_until']>time.monotonic()+3 and not chase.sprint(cid)
    assert chase.snapshot('player',cid)['me']['sprint_cd']>18
    g=[[0]*N for _ in range(N)];m={'x':3.5,'y':3.5};q={'x':5.5,'y':3.5};assert line_of_sight(g,m,q);g[3][4]=1;assert not line_of_sight(g,m,q)
    # Force a lost target and verify no teleport and pursuit state reset.
    chase.world['grid']=g;chase.world['items']=[];chase.world['exit']=[29.5,29.5];cp.update(x=5.5,y=3.5,threat=False)
    for other in chase.players.values():
        if other is not cp:other.update(x=25.5,y=25.5)
    chase.mobs=[dict(m,last_seen=(4.5,2.5),last_seen_at=time.monotonic()-11,target_slot=cp['slot'],chase=15,speed=4.1,trail=[],last_mark=time.monotonic())]
    chase.step(.05);mob=chase.mobs[0];assert mob['target_slot'] is None and mob['chase']==0 and mob['speed']==1.55 and math.hypot(mob['x']-3.5,mob['y']-3.5)<.1
    print('PASS: sprint threat gate, duration, cooldown, wall sight occlusion and ten-second pursuit release')
    vg=[[0]*N for _ in range(N)];vp={'x':10.5,'y':10.5};assert line_of_sight(vg,vp,{'x':13.5,'y':10.5},PLAYER_VISION)
    assert not line_of_sight(vg,vp,{'x':14.5,'y':10.5},PLAYER_VISION) and line_of_sight(vg,vp,{'x':14.5,'y':10.5},PLAYER_VISION_BOOST)
    vg[10][11]=1;assert not line_of_sight(vg,vp,{'x':12.5,'y':10.5},PLAYER_VISION_BOOST)
    assert not line_of_sight(vg,vp,{'x':11.5,'y':11.5},PLAYER_VISION_BOOST)
    chase.world['grid']=vg;chase.world['items']=[{'x':10.5,'y':13.5,'kind':0},{'x':10.5,'y':14.5,'kind':1},{'x':12.5,'y':10.5,'kind':2}];cp.update(x=10.5,y=10.5,light=time.monotonic()+LIGHT_DURATION)
    visible=chase.snapshot('player',cid)['world']['items'];assert len(visible)==2
    cp['light']=time.monotonic()-.01;visible=chase.snapshot('player',cid)['world']['items'];assert len(visible)==1 and chase.snapshot('player',cid)['me']['light']==0
    chase.set_lights(True);assert len(chase.snapshot('player',cid)['world']['items'])==3;chase.set_lights(False)
    print('PASS: exact circular radius, blocked wall/corner rays, server light expiry, admin exception')
    sh=Arena();pa=sh.new('Pusher',0);pb=sh.new('Ally',0);pc=sh.new('Other team',1);sh.fill(0);sh.begin(0,countdown=0)
    p,q=sh.players[pa],sh.players[pb];p.update(x=10.5,y=10.5,online=True,immune=0);q.update(x=11.5,y=10.5,online=True,immune=0)
    sh.world['grid']=[[int(x==0 or y==0 or x==N-1 or y==N-1) for x in range(N)] for y in range(N)]
    sh.world['items']=[];sh.world['exit']=[29.5,29.5]
    for other in sh.players.values():
        if other is not p and other is not q:other.update(x=25.5,y=25.5)
    assert not sh.push(pa,q['slot'])
    m={'x':15.5,'y':10.5,'angle':0,'kind':'doctor','chase':0,'speed':1.55,'trail':[]}
    sh.mobs=[m]
    assert sh.snapshot('player',pa)['push_targets']==[{'slot':q['slot'],'name':'Ally'}]
    sh.world['grid'][10][13]=1;assert not sh.push(pa,q['slot']);sh.world['grid'][10][13]=0
    assert not sh.push(pc,q['slot'])
    assert sh.push(pa,q['slot']) and q.get('knock') is not None and q['x']==11.5 and p['push_ready']>time.monotonic()+19 and q['pushed_until']>time.monotonic() and not sh.push(pa,q['slot'])
    assert m['forced_slot']==q['slot'] and m['forced_until']>time.monotonic()
    sh.advance_knock(q,.1);assert 12.49<q['x']<12.51 and not q['dead_until']
    for _ in range(5):sh.advance_knock(q,.1)
    assert q['deaths']==1 and q['dead_until']>time.monotonic() and m['stunned_until']>time.monotonic()+1.45
    mx,my=m['x'],m['y'];sh.step(.05);assert (m['x'],m['y'])==(mx,my)
    assert sh.snapshot('screen')['mobs'][0]['stun']>1.3
    q['deaths']=2;p['deaths']=1;sh.finish(p)
    assert sh.records[0]['deaths']==3 and sh.leaderboard()[0]['deaths']==3
    print('PASS: physical four-tile shove, swept collision, 1.5-second monster stun, wall safety, cooldown and team death total')
    for mi in range(5):
        ar=Arena();pid=ar.new('Move test',0);ar.fill(0);ar.begin(0,countdown=0,map_index=mi)
        pl=ar.players[pid];pl['online']=True
        floor=next((x+.5,y+.5) for y,row in enumerate(ar.world['grid']) for x,v in enumerate(row) if not v and [x+.5,y+.5]!=ar.world['exit'])
        assert ar.relocate(ar.round_id,'player',pl['slot'],*floor)==floor and (pl['x'],pl['y'])==floor
        ar.mobs=[{'id':0,'x':floor[0],'y':floor[1],'chase':12,'speed':4.0}]
        assert ar.relocate(ar.round_id,'monster',0,*floor)==floor and ar.mobs[0]['chase']==0
        for args in [(ar.round_id,'player',pl['slot'],0.5,0.5),('old-round','player',pl['slot'],*floor),(ar.round_id,'monster',999,*floor),(ar.round_id,'player',pl['slot'],float('nan'),2)]:
            try:ar.relocate(*args);raise AssertionError('Invalid relocation allowed')
            except ValueError:pass
        assert ar.relocations==2 and 'round_id' not in ar.snapshot('player',pid) and 'round_id' not in ar.snapshot('screen')
    print('PASS: administrator relocation in all five maps, wall and invalid target rejection, stale round and private control state')
    for mi in range(5):
        for direction in ('right','left','down','up'):
            r=Arena();pid=r.new('Target',0);sid=r.new('Protected',0);safeid=r.new('Safe',0);otherid=r.new('Waiting',1);r.fill(0);r.begin(0,countdown=0,map_index=mi)
            t=r.players[pid];shielded=r.players[sid];safe=r.players[safeid];h=direction in ('right','left')
            t.update(x=10.5,y=10.5,immune=0);shielded.update(x=11.5 if h else 10.5,y=10.5 if h else 11.5,immune=0,shield=time.monotonic()+20);safe.update(x=10.5 if h else 13.5,y=13.5 if h else 10.5,immune=0)
            original=clone(r.world['grid']);r.launch_raid(r.round_id,direction,10);a=r.raid;assert r.raid_snapshot(time.monotonic())['warning']>2.9 and 'raid' not in r.snapshot('player',otherid)
            assert r.snapshot('player',pid)['raid']['direction']==direction and r.snapshot('screen')['raid']['id']==a['id']
            try:r.launch_raid(r.round_id,direction,10);raise AssertionError('Duplicate raid allowed')
            except ValueError:pass
            r.step_raid(a['start']-.01,[t,shielded,safe]);assert not t['dead_until']
            r.step_raid(a['start']+2,[t,shielded,safe]);assert t['deaths']==1 and t['event']['kind']=='caught_oni' and not shielded['dead_until'] and shielded['shield']==0 and not safe['dead_until'] and r.raid is None
            assert r.world['grid']==original
            r.launch_raid(r.round_id,direction,10);r.finish();assert r.raid is None
    print('PASS: ONI raid in all five maps and four directions, 3-second warning, shield, swept hit, safe lane, original walls and round cleanup')
    print('PASS: teammate-only directional calls, 20-second cooldown, 3-second expiry, dead player restriction and round reset')
    for i,kind in enumerate(ENEMY_TYPES):
        wave=Arena();wave.fill(0);wave.begin(0,countdown=0,map_index=i);wave.next_mob=0;wave.step(.05)
        assert len(wave.mobs)==INITIAL_ENEMIES and all(m['kind']==kind for m in wave.mobs)
        assert all(wave.valid(m['x'],m['y']) for m in wave.mobs)
        for _ in range(5):wave.next_mob=0;wave.step(.05)
        assert len(wave.mobs)==MAX_ENEMIES
    print('PASS: five enemy types, seven-enemy initial wave, ten-enemy cap, valid spawn cells')
    prep=Arena();prep.fill(3);prep.begin(3);assert prep.counts(3)==7 and len(prep.players)==7 and prep.snapshot('screen')['countdown']>4.8 and prep.snapshot('screen')['elapsed']==0
    initial=[(p['x'],p['y']) for p in prep.players.values()];prep.next_mob=0;prep.step(.1);assert not prep.mobs and initial==[(p['x'],p['y']) for p in prep.players.values()]
    prep.fill(4);assert prep.counts(4)==7 and prep.active==3
    try:prep.fill(3);raise AssertionError('Active team fill allowed')
    except ValueError:pass
    prep.start=time.monotonic()-.02;prep.step(.05);assert prep.snapshot('screen')['countdown']==0 and len(prep.mobs)==INITIAL_ENEMIES
    print('PASS: one filled team can start alone; five-second countdown freezes movement and monsters, clear timer starts at GO')
    testops=Arena();testops.fill(2);assert testops.counts(2)==7;testops.remove(2,3);assert testops.counts(2)==6;testops.fill(2);assert testops.counts(2)==7
    assert chase_speed(0)==1.55 and chase_speed(8)>chase_speed(2) and chase_speed(30)==4.15
    print('PASS: 51/49 probabilistic loot, rare wall-break pickup, accelerating pursuit, team capacity, light item, shield, monster catch, respawn, DNF')
    a=app()
    async with TestClient(TestServer(a)) as c:
        assert (await (await c.get('/health')).json())['capacity']==70
        assert (await c.get('/')).status==200
        assert (await c.get('/qr')).status==200
        assert (await c.get('/practice')).status==200
        for i,theme in enumerate(THEMES):
            train=await (await c.get('/practice?map='+str(i))).json();assert train['theme']==theme and train['grid']!=MAPS[i]['grid']
        print('PASS: five distinct practice maps and matching themes without exposing competition layouts')
        admin=await c.ws_connect('/ws');await admin.send_json({'type':'hello','role':'admin','pin':'test-pin'});assert (await admin.receive_json())['type']=='state'
        screen=await c.ws_connect('/ws');await screen.send_json({'type':'hello','role':'screen'})
        clients=[]
        for t in range(10):
            for i in range(7):
                s=await c.ws_connect('/ws');await s.send_json({'type':'hello','role':'player'});await s.send_json({'type':'join','name':str(t)+'-'+str(i),'team':t});clients.append(s)
                while True:
                    m=await s.receive_json()
                    if m['type']=='joined':break
        arena=a['arena'];assert len(arena.players)==70;assert arena.assignment==[None]*10
        await admin.send_json({'type':'start','team':0,'map':2});await asyncio.sleep(.15);assert arena.phase=='running' and arena.snapshot('screen')['countdown']>4 and arena.world['theme']==THEMES[2]
        assert arena.snapshot('player',next(iter(arena.players)))['elapsed']==0
        await clients[0].send_json({'type':'move','x':1,'y':0});await asyncio.sleep(.12);assert next(iter(arena.players.values()))['dx']==0
        arena.start=time.monotonic()-.01
        pid,p=next(iter(arena.players.items()));private=arena.snapshot('player',pid);assert 'players' not in private and 'starts' not in private['world'];assert all('kind' not in it for it in private['world']['items']);assert len(arena.snapshot('screen')['players'])==7
        rp=arena.players[pid];rc=next((x+.5,y+.5) for y,row in enumerate(arena.world['grid']) for x,v in enumerate(row) if not v and [x+.5,y+.5]!=arena.world['exit'] and math.hypot(x+.5-rp['x'],y+.5-rp['y'])>3)
        before=arena.relocations
        await clients[0].send_json({'type':'relocate','round_id':arena.round_id,'entity':'player','id':rp['slot'],'x':rc[0],'y':rc[1]});await asyncio.sleep(.12);assert arena.relocations==before
        await admin.send_json({'type':'relocate','round_id':arena.round_id,'entity':'player','id':rp['slot'],'x':rc[0],'y':rc[1]});await asyncio.sleep(.12);assert arena.relocations==before+1 and math.hypot(rp['x']-rc[0],rp['y']-rc[1])<.5
        print('PASS: administrator-only relocation over WebSocket')
        await clients[0].send_json({'type':'raid','round_id':arena.round_id,'direction':'right','lane':10});await asyncio.sleep(.12);assert arena.raid is None
        await admin.send_json({'type':'raid','round_id':arena.round_id,'direction':'right','lane':10});await asyncio.sleep(.12);assert arena.raid and arena.snapshot('screen')['raid']['warning']>2
        arena.raid=None
        print('PASS: administrator-only ONI attack command over WebSocket')
        await admin.send_json({'type':'lights','on':True});await asyncio.sleep(.12);assert arena.lights_on and arena.snapshot('player',pid)['me']['lights_on'] and not arena.snapshot('player',list(arena.players)[7])['me']['lights_on']
        await clients[0].send_json({'type':'lights','on':False});await asyncio.sleep(.12);assert arena.lights_on
        await admin.send_json({'type':'lights','on':False});await asyncio.sleep(.12);assert not arena.snapshot('player',pid)['me']['lights_on']
        print('PASS: operator lights toggle, current team only, unauthorized player cannot change lighting')
        await admin.send_json({'type':'broadcast','mode':'follow','slot':2});await asyncio.sleep(.12);assert arena.snapshot('screen')['broadcast']=={'mode':'follow','slot':2} and 'broadcast' not in arena.snapshot('player',pid)
        await clients[0].send_json({'type':'broadcast','mode':'overview'});await asyncio.sleep(.12);assert arena.broadcast['mode']=='follow'
        await admin.send_json({'type':'broadcast','mode':'overview'});await asyncio.sleep(.12);assert arena.broadcast['mode']=='overview'
        print('PASS: operator-controlled broadcast and private participant data')
        await clients[0].send_json({'type':'call'});await asyncio.sleep(.12);assert arena.players[pid]['call_ready']>time.monotonic()+18 and len(arena.snapshot('player',list(arena.players)[1])['calls'])==1 and 'calls' not in arena.snapshot('player',list(arena.players)[7]);
        p['x'],p['y']=arena.world['exit'];arena.step(.05);assert arena.phase=='finished' and arena.records[0]['winner']==p['name'] and arena.broadcast['mode']=='results' and arena.leaderboard()[0]['rank']==1
        arena.lobby();await admin.send_json({'type':'remove','team':1,'slot':0});await asyncio.sleep(.1);assert arena.counts(1)==6
        await admin.send_json({'type':'fill','team':1});await asyncio.sleep(.1);assert arena.counts(1)==7 and any(p['cpu'] for p in arena.players.values() if p['team']==1)
        arena.reset();assert not arena.players and not arena.records
        await asyncio.gather(*(s.close() for s in clients),admin.close(),screen.close())
    standings=Arena();standings.records={0:{'seconds':42.125,'winner':'A'},1:{'seconds':35.1,'winner':'B'},2:{'seconds':None,'winner':'DNF'},3:{'seconds':35.1,'winner':'C'}}
    assert [(r['team'],r['rank']) for r in standings.leaderboard()]==[(1,1),(3,1),(0,3),(2,None)]
    print('PASS: team clear time ascending, tied ranks and DNF last')
    print('PASS: five reachable maps, 70 WebSocket players, 10 teams, manual map selection, admin start, private position, finish, reset, HTTP/QR')
if __name__=='__main__':
    if '--test' in sys.argv:asyncio.run(test())
    else:web.run_app(app(),host='0.0.0.0',port=int(os.getenv('PORT','10000')))
