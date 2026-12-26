// Exact integer certificate for the second ten-cell start and published nine-cell spiral.
// The published Nine2.lean grammar (MIT, Henrique Balieiro) is embedded below.
// https://github.com/henriquebalieiro/langton-ant-10-squares/blob/main/lean/Nine2.lean
import assert from 'node:assert/strict';
const blocks=[{"w":"RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR","a":6,"k":2,"ux":0,"uy":-4},{"w":"RRRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRLRRLLRRRRLLRRLRLLRLRRRRLRRLLLLRRLLLLRRLRRRRLRLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLLLLRRLLRRRRLLRRLRLLRRLLLLRRLLRLRLRRRRLLLLRLR","a":1,"k":0,"ux":0,"uy":0},{"w":"RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR","a":6,"k":2,"ux":4,"uy":0},{"w":"RRRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR","a":1,"k":0,"ux":0,"uy":0},{"w":"RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR","a":2,"k":0,"ux":4,"uy":0},{"w":"RRRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLRLLRRRRLLRLRLRRRRLLLLRLR","a":1,"k":0,"ux":0,"uy":0},{"w":"RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR","a":6,"k":2,"ux":0,"uy":4},{"w":"RRRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRRRRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLLLLRRRRLRLLLLRLRRRRLLLLRLRRRRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLRLLRRRRLLRLRLRRRRLLLLRLR","a":1,"k":0,"ux":0,"uy":0},{"w":"RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR","a":6,"k":2,"ux":-4,"uy":0},{"w":"RRRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLLLLRRRRLRLLLLRLRRRRLLLLRLRRRRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLRLLRRRRLLRLRLRRRRLLLLRLR","a":1,"k":0,"ux":0,"uy":0},{"w":"RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR","a":6,"k":2,"ux":0,"uy":-4},{"w":"RRRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRRRRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLLLLRRRRLRLLLLRLRRRRLLLLRLRRRRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLRLLRRRRLLRLRLRRRRLLLLRLR","a":1,"k":0,"ux":0,"uy":0},{"w":"RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR","a":6,"k":2,"ux":4,"uy":0},{"w":"RRRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRRRRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR","a":1,"k":0,"ux":0,"uy":0},{"w":"RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR","a":1,"k":0,"ux":4,"uy":0},{"w":"RRRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRLRRLLRRRRLLRRLRLLRLRRRRLRRLLLLRRLLLLRRLRRRRLRLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLLLLRRLLRRRRLLRRLRLLRRLLLLRRLLRLRLRRRRLLLLRLR","a":1,"k":0,"ux":0,"uy":0},{"w":"RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR","a":8,"k":2,"ux":0,"uy":4},{"w":"RRRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRLRRLLRRRRLLRRLRLLRLRRRRLRRLLLLRRLLLLRRLRRRRLRLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLLLLRRLLRRRRLLRRLRLLRRLLLLRRLLRLRLRRRRLLLLRLR","a":1,"k":0,"ux":0,"uy":0},{"w":"RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR","a":6,"k":2,"ux":-4,"uy":0},{"w":"RRRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRRRRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRLRRLLRRRRLLRRLRLLRLRRRRLRRLLLLRRLLLLRRLRRRRLRLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLLLLRRLLRRRRLLRRLRLLRRLLLLRRLLRLRLRRRRLLLLRLR","a":1,"k":0,"ux":0,"uy":0}];
const seed10=[[-2,1],[3,4],[4,4],[5,5],[4,7],[5,8],[5,10],[3,8],[4,8],[5,14]],seed9=[[-2,1],[3,4],[4,4],[5,5],[4,7],[5,8],[5,10],[2,7],[5,14]];
const D=[[0,1],[1,0],[0,-1],[-1,0]], key=(x,y)=>`${x},${y}`, point=k=>k.split(',').map(Number);
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const word=m=>blocks.map(b=>b.w.repeat(b.a+b.k*m)).join('');
const fold1=(v,lo,hi)=>v<lo?v+4:v>=hi?v-4:v;
const fold=([x,y])=>[fold1(x,2,6),fold1(y,-5,9)];
const mod=(x,n)=>((x%n)+n)%n;
function pull(u,v,lo,hi){
 const first=lo+mod(u-lo,4),last=hi-1-mod(hi-1-u,4);
 return [u<=first?u-4:u<=last?u:u+4,v>=last?v+4:v>=first?v:v-4];
}
function walk(b,p,d,n){
 b=new Set(b);let [x,y]=p,w=[],reads=[];
 for(let i=0;i<n;i++){let k=key(x,y),l=b.has(k);reads.push([x,y]);w.push(l?'L':'R');if(l)b.delete(k);else b.add(k);d=(d+(l?3:1))%4;x+=D[d][0];y+=D[d][1]}
 return{b,p:[x,y],d,w:w.join(''),reads};
}
function trace(w,p,d){
 let [x,y]=p,reads=[];
 for(const c of w){reads.push([x,y]);d=(d+(c==='L'?3:1))%4;x+=D[d][0];y+=D[d][1]}
 return{p:[x,y],d,reads};
}
function labels(p,d,m){
 let out=[];
 for(const b of blocks){
  let copies=b.a+b.k*m;assert(copies>=1);
  let one=trace(b.w,p,d),dx=one.p[0]-p[0],dy=one.p[1]-p[1];
  if(copies>1){assert.equal(one.d,d);assert.equal(Math.abs(dx)+Math.abs(dy),4);assert.equal(dx*dy,0)}
  for(const [x,y] of one.reads){let x2=x+dx*(copies-1),y2=y+dy*(copies-1);out.push([Math.min(x,x2),Math.max(x,x2),Math.min(y,y2),Math.max(y,y2)])}
  let end=trace(b.w.repeat(copies),p,d);p=end.p;d=end.d;
 }
 return{out,p,d};
}
const a=walk(seed9.map(z=>key(...z)),[0,0],0,10023);
const b=walk(a.b,a.p,a.d,word(0).length),c=walk(b.b,b.p,b.d,word(1).length);
assert.equal(b.w,word(0));assert.equal(c.w,word(1));
assert(eq([...a.p,a.d],[-24,15,3]));assert(eq([...b.p,b.d],[-28,19,3]));assert(eq([...c.p,c.d],[-32,23,3]));
const e0=labels(a.p,a.d,0),e1=labels(b.p,b.d,1);
assert(eq(e0.p,b.p));assert(eq(e1.p,c.p));assert.equal(e0.out.length,e1.out.length);
for(let i=0;i<e0.out.length;i++){let [x0,x1,y0,y1]=e0.out[i];assert(eq([...pull(x0,x1,2,6),...pull(y0,y1,-5,9)],e1.out[i]))}
const R=new Set(b.reads.map(z=>key(...z))),pulled=new Set();
for(let k of a.b){let [x,y]=point(k);for(let u of [x-4,x,x+4])for(let v of [y-4,y,y+4])if(eq(fold([u,v]),[x,y]))pulled.add(key(u,v))}
const diff=(x,y)=>[...x].filter(k=>!y.has(k)).concat([...y].filter(k=>!x.has(k)));
function avoids(k,positive){
 let z=point(k);if(positive)z=fold(z);let visited=new Set();
 while(!visited.has(key(...z))){let k=key(...z);if(R.has(k))return false;visited.add(k);z=fold(z)}
 return true;
}
const dd=diff(b.b,pulled);assert(dd.every(k=>avoids(k,true)));
assert(blocks[0].k>0&&[...blocks[1].w].some((c,i)=>c!==blocks[0].w[i%blocks[0].w.length]));
const t=walk(seed10.map(z=>key(...z)),[0,0],0,10035);
assert(eq([...t.p,t.d],[...a.p,a.d]));
const da=diff(t.b,a.b);assert(da.every(k=>avoids(k,false)));
console.log(JSON.stringify({nine_start:seed9,ten_start:seed10,nine_lap_time:10023,ten_lap_time:10035,pose:[...a.p,a.d],lap:word(0).length,lap_growth:word(1).length-word(0).length,fold_bands:[[2,6],[-5,9]],label_count:e0.out.length,fold_discrepancies:dd.length,alignment_differences:da.map(point),all_checks_passed:true},null,2));
