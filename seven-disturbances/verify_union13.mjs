// Exhaustive restricted-union check; exact integer ray certificates.
const step=[1,65536,-1,-65536];
const code=([x,y])=>x*65536+y;
const decode=p=>{const x=Math.round(p/65536);return [x,p-x*65536]};
const blank="RRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLLLLRRLLRRRRLLRRLRLLRLLRLRLLRRRRLLRLLRRRRLLRRRRLLRLRRRRLRLLLLRR";
export function highway(seed,max=262144){
 const s=new Set(seed.map(code)),P=new Int32Array(max+1),W=new Uint8Array(max+1),heading=new Uint8Array(max+1);
 let x=0,d=0,n=0;
 const tog=(a,p)=>{if(!a.delete(p))a.add(p)};
 function chk(){
  let t=n-104;
  while(t>0&&W[t-1]===W[t+103])t--;
  if(n-104-t<416||heading[t]!==heading[t+104])return false;
  let D=P[t+104]-P[t],[dx,dy]=decode(D);
  if(Math.abs(dx)!==2||Math.abs(dy)!==2)return false;
  let w=Array.from(W.slice(t,t+104),b=>b?"L":"R").join("");
  if(!(blank+blank).includes(w))return false;
  // a = board at t+104, b = board at t.
  let a=new Set(s);
  for(let j=t+104;j<n;j++)tog(a,P[j]);
  let b=new Set(a);
  for(let j=t;j<t+104;j++)tog(b,P[j]);
  let hits=new Map(),m=dy/dx;
  const key=(u,v)=>2*(v-m*u)+(u&1);
  for(let j=t;j<t+104;j++){
   let [u,v]=decode(P[j]),k=key(u,v),l=Math.sign(dx)*u;
   hits.set(k,Math.min(l,hits.get(k)??Infinity));
  }
  const onRay=p=>{let [u,v]=decode(p);return (hits.get(key(u,v))??Infinity)<=Math.sign(dx)*u};
  // Compare a moved back by D with b, testing both halves of symmetric difference.
  for(const p of a){let q=p-D;if(!b.has(q)&&onRay(q))return false}
  for(const p of b)if(!a.has(p+D)&&onRay(p))return false
  return {onset:t,shift:[dx,dy],replayed:n};
 }
 for(const q of [8192,32768,65536,131072,262144,524288,1048576].filter(z=>z<=max)){
  for(;n<q;n++){P[n]=x;heading[n]=d;const b=s.delete(x);if(!b)s.add(x);W[n]=+b;d=(d+(b?3:1))&3;x+=step[d]}
  let r=chk();if(r)return r;
 }
 return false;
}
const T=[[-2,1],[3,4],[4,4],[5,5],[4,7],[5,8],[5,9],[6,9],[5,10]];
const U=[...T,[3,8],[4,8],[2,7],[5,14]];
const masks=[2047,2559,5951,6463];
let records=[],unknown=[],maxOnset=0;
for(let mask=0;mask<(1<<U.length);mask++){
 if(masks.includes(mask))continue;
 const result=highway(U.filter((_,i)=>(mask>>i)&1));
 if(!result)unknown.push(mask);else {records.push({mask,...result});maxOnset=Math.max(maxOnset,result.onset)}
}
console.log(JSON.stringify({U,exceptions:masks.map(mask=>({mask,seed:U.filter((_,i)=>(mask>>i)&1)})),certified:records.length,unknown,maxOnset,records},null,2));
if(unknown.length)process.exitCode=1;
