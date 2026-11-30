"use strict";

// Exact arithmetic certificate for the two calculations in the manuscript.
// Run with Node.js. No dependencies.
//
// In the ring of Gaussian dyadic Laurent polynomials in z, store coefficients
// of x^alpha s^j t^k. The four x variables are stereographic coordinates.
// Spatial degree is at most two, the order in s is at most two, and the
// order in t is the specified bound. Set cos(theta)=(z+z^-1)/2 and
// sin(theta)=(z-z^-1)/(2i). The two base-five separators are 625 and 3125.
// BigInt handles all Laurent coefficients. Ordinary numbers represent indices
// and exactly representable dyadic scalar constants.

function verify(diagonal, order) {
  const Z={d:0,m:new Map()};
  function polish(d,m){
   for(const [k,[a,b]] of m)if(!a&&!b)m.delete(k);
   if(!m.size)return Z;
   while(d>0&&[...m.values()].every(([a,b])=>!(a&1n)&&!(b&1n))){m=new Map([...m].map(([k,[a,b]])=>[k,[a>>1n,b>>1n]]));d--;}
   return {d,m};
  }
  function rational(x){
   if(!x)return Z;let d=0;while(!Number.isInteger(x)){x*=2;d++;if(d>20)throw Error("nondyadic");}
   return {d,m:new Map([[0,[BigInt(x),0n]]])};
  }
  function addP(a,b){
   if(!a.m.size)return b;if(!b.m.size)return a;
   const d=Math.max(a.d,b.d), x=BigInt(d-a.d), y=BigInt(d-b.d), m=new Map();
   for(const [k,[r,i]] of a.m)m.set(k,[r<<x,i<<x]);
   for(const [k,[r,i]] of b.m){const [v,w]=m.get(k)??[0n,0n];m.set(k,[v+(r<<y),w+(i<<y)]);}
   return polish(d,m);
  }
  function negP(a){return {d:a.d,m:new Map([...a.m].map(([k,[r,i]])=>[k,[-r,-i]]))};}
  function mulP(a,b){
   if(!a.m.size||!b.m.size)return Z;
   const m=new Map();
   for(const [k,[r,i]] of a.m)for(const [j,[v,w]] of b.m){const [x,y]=m.get(k+j)??[0n,0n];m.set(k+j,[x+r*v-i*w,y+r*w+i*v]);}
   return polish(a.d+b.d,m);
  }
  const scP=(a,b)=>mulP(a,rational(b));
  function scalar(a){if(!a.m.size)return 0; const e=a.m.get(0);if(a.m.size!==1||!e||e[1])throw Error("not constant");return Number(e[0])/2**a.d;}
  const C=polish(1,new Map([[1,[1n,0n]],[-1,[1n,0n]]]));
  const D=polish(1,new Map([[1,[0n,-1n]],[-1,[0n,1n]]]));
  const c=(value,id=0)=>{const p=typeof value==="number"?rational(value):value;return p.m.size?new Map([[id,p]]):new Map();};
  const mon=[]; for(let tt=0;tt<=order;tt++)for(let ss=0;ss<=2;ss++){
   const start=tt*3125+ss*625, ids=[1,5,25,125];
   mon.push(start);
   for(let i=0;i<4;i++){mon.push(start+ids[i]);for(let k=i;k<4;k++)mon.push(start+ids[i]+ids[k]);}
  }
  const slot=new Set(mon), ids=[1,5,25,125], X=ids.map(id=>c(1,id)), S=c(1,625), T=c(1,3125);
  const val=(a,k=0)=>a.get(k)??Z;
  function sum(...terms){const r=new Map();for(const a of terms)for(const [k,v] of a){const p=addP(val(r,k),v);if(p.m.size)r.set(k,p);else r.delete(k);}return r;}
  function scale(a,f){if(!f)return new Map();const p=rational(f);return new Map([...a].map(([k,v])=>[k,mulP(v,p)]));}
  function sub(a,b){return sum(a,scale(b,-1));}
  function mul(a,b){const r=new Map();for(const [i,v] of a)for(const [j,w] of b){const k=i+j;if(!slot.has(k))continue;const p=addP(val(r,k),mulP(v,w));if(p.m.size)r.set(k,p);else r.delete(k);}return r;}
  function inv(a){const v=scalar(val(a)), pos=[...a].filter(([k])=>k), out=c(1/v); if(!pos.length)return out; for(const k of mon.slice().sort((a,b)=>a-b)){if(!k)continue;let p=Z;for(const [j,x] of pos){const y=out.get(k-j);if(y)p=addP(p,mulP(x,y));}if(p.m.size)out.set(k,scP(p,-1/v));}return out;}
  const dot=(a,b)=>sum(...a.map((a,i)=>mul(a,b[i])));
  const cross=(a,b)=>a.map((_,i)=>sub(mul(a[(i+1)%3],b[(i+2)%3]),mul(a[(i+2)%3],b[(i+1)%3])));
  const vs=(a,k)=>a.map(x=>mul(x,k));
  const va=(a,b)=>a.map((x,i)=>sum(x,b[i]));
  const vj=a=>a.map(x=>c(x));
  const matrix=(n,f)=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>f(i,j)));
  function invert(M){const l=M.length, a=M.map((r,i)=>r.concat(Array.from({length:l},(_,j)=>c(i===j?1:0))));for(let j=0;j<l;j++){const p=inv(a[j][j]);a[j]=a[j].map(x=>mul(x,p));for(let i=0;i<l;i++)if(i!==j){const d=a[i][j];a[i]=a[i].map((x,k)=>sub(x,mul(d,a[j][k])));}}return a.map(row=>row.slice(l));}
  function deriv(a,x){const code=ids[x], out=new Map();for(const [i,p] of a){const k=Math.floor(i/code)%5;if(k)out.set(i-code,scP(p,k));}return out;}
  function metricAt(){
   const q3=diagonal?[1,0,0]:[0,0,1];
   const p0s=diagonal?[vj([0,C,negP(D)]),vj([0,C,D])]:[vj([D,C,0]),vj([negP(D),C,0])];
   const chart=[];
   for(let f=0;f<2;f++){
    const p0=p0s[f], tangent=cross(vj(q3),p0), normal=vj(q3), x=X[2*f],y=X[2*f+1];
    const r=scale(sum(mul(x,x),mul(y,y)),.25), inverse=inv(sum(c(1),r));
    const p=vs(va(va(vs(p0,sub(c(1),r)),vs(tangent,x)),vs(normal,y)),inverse);
    const d=[tangent,normal].map((v,a)=>vs(va(v,vs(va(p0,p),scale(a===0?x:y,-.5))),inverse));
    chart.push({p,d,inverse});
   }
   const cov=(omega,f,i)=>dot(cross(omega,chart[f].p),chart[f].d[i]);
   const eye=(i,l)=>c(i===l?1:0);
   const KK=Array.from({length:4},(_,i)=>Array.from({length:3},(_,j)=>cov([eye(0,j),eye(1,j),eye(2,j)],i>>1,i%2)));
   const orb=matrix(3,(i,j)=>sum(...chart.map(({p})=>sub(eye(i,j),mul(p[i],p[j])))));
   const A=invert(matrix(3,(i,j)=>sum(eye(i,j),mul(orb[i][j],T))));
   const g=matrix(4,(i,j)=>scale(sub(i===j?mul(chart[i>>1].inverse,chart[i>>1].inverse):c(0),mul(dot(KK[i],A.map(a=>dot(a,KK[j]))),T)),.5));
   const roundCov=(omega,odd=false)=>KK.map((r,i)=>scale(dot(r,omega),odd&&i>=2?-1:1));
   const sharp=(x)=>x.map((r,i)=>mul(r,inv(mul(chart[i>>1].inverse,chart[i>>1].inverse))));
   const flat=(x)=>g.map(row=>dot(row,sharp(x)));
   const K=w=>flat(roundCov(w));const J=w=>flat(roundCov(w,true));const ex=vj([1,0,0]);
  
   if(diagonal){
   const [p1,p2]=chart.map(x=>x.p), u=dot(p1,p2), plus=va(p1,p2), minus=va(p2,vs(p1,c(-1)));
   const od=(v,w)=>matrix(4,(i,j)=>scale(sum(mul(v[i],w[j]),mul(v[j],w[i])),.5));
   const ha=od(K(plus),K(ex)), ha2=od(K(minus),J(ex));
   return matrix(4,(i,j)=>sum(g[i][j],mul(S,sum(mul(scale(sub(u,c(3)),.5),ha[i][j]),mul(scale(sub(c(1),u),1.5),ha2[i][j])))));
   }
   const ez=vj([0,0,1]), od=(v,w)=>matrix(4,(i,j)=>scale(sum(mul(v[i],w[j]),mul(v[j],w[i])),.5));
   const Hd=od(K(ex),J(ez)), Hd2=od(J(ez),J(ez));
   const jx=sharp(roundCov(ex,true));
   const HddScale=scale(mul(inv(sum(c(1),scale(T,2))),dot(jx,g.map(row=>dot(row,jx)))),.25);
   return matrix(4,(i,j)=>sum(g[i][j],mul(S,Hd[i][j]),mul(mul(S,S),mul(HddScale,Hd2[i][j]))));
  }
  function extract(){
   const g=metricAt(), zeroX=a=>new Map([...a].filter(([i])=>i%625===0));
   const gi=invert(g.map(r=>r.map(zeroX)));
   const gamma=(i,j,k)=>zeroX(scale(sum(deriv(g[j][k],i),deriv(g[i][k],j),scale(deriv(g[i][j],k),-1)),.5));
   const G=matrix(4,(i,j)=>Array.from({length:4},(_,k)=>gamma(i,j,k)));
   const cache=new Map();
   function r(i,j,k,l){
    const id=1000*i+100*j+10*k+l;if(cache.has(id))return cache.get(id);
    const term=zeroX(scale(sum(deriv(deriv(g[i][l],j),k),deriv(deriv(g[j][k],i),l),scale(deriv(deriv(g[i][k],j),l),-1),scale(deriv(deriv(g[j][l],i),k),-1)),.5));
    const result=sum(term,dot(G[i][l],gi.map(row=>dot(row,G[j][k]))),scale(dot(G[i][k],gi.map(row=>dot(row,G[j][l]))),-1));
    cache.set(id,result);return result;
   }
   const [e,f,u,v]=[[0,-1,0,1],[0,-1,0,-1],[1,0,1,0],[-1,0,1,0]];
   function R(a,b,c,d){const out=[];for(let i=0;i<4;i++)if(a[i])for(let j=0;j<4;j++)if(b[j])for(let k=0;k<4;k++)if(c[k])for(let l=0;l<4;l++)if(d[l])out.push(scale(r(i,j,k,l),a[i]*b[j]*c[k]*d[l]));return sum(...out);}
   const H11=scale(R(e,v,e,v),2),H22=scale(R(u,f,u,f),2),H12=scale(sum(R(e,f,u,v),R(e,v,u,f)),2);
   const r1=scale(R(e,v,u,v),2),r2=scale(R(u,f,u,v),2);
   const keep=(a,s)=>new Map(Array.from({length:order+1},(_,t)=>[t*3125,val(a,t*3125+s*625)]).filter(([,v])=>v.m.size));
   const [A,B,E]=[H11,H22,H12].map(a=>keep(a,0));
   const [rA,rB]=[r1,r2].map(a=>keep(a,1));
   const det=sub(mul(A,B),mul(E,E));
   const num=sum(mul(B,mul(rA,rA)),mul(A,mul(rB,rB)),scale(mul(E,mul(rA,rB)),-2));
  
   if(diagonal){
   const curvature=val(R(u,v,u,v),1250);
   const U=addP(mulP(C,C),negP(mulP(D,D))), U2=mulP(U,U), U3=mulP(U,U2), U4=mulP(U,U3);
   const desired=scP([scP(U4,4),scP(U3,-18),scP(U2,19),scP(U,6),rational(-9)].reduce(addP),.5);
   const D3=val(det,3*3125), N3=val(num,3*3125);
   const residual=addP(scP(mulP(D3,addP(curvature,negP(desired))),2),negP(N3));
   const desc=p=>({d:p.d,m:[...p.m].sort((a,b)=>a[0]-b[0]).map(([k,[a,b]])=>[k,a.toString(),b.toString()])});
   return {detLow:[0,1,2].map(k=>val(det,k*3125).m.size),numLow:[0,1,2].map(k=>val(num,k*3125).m.size),det3:desc(D3),N3:desc(N3),curvature:desc(curvature),residual:desc(residual)};
   }
   const Q=keep(R(u,v,u,v),2);
   const test=sub(scale(mul(det,Q),2),num);
   return {nonzero:[...test.keys()].map(k=>k/3125), determinantOrder:[...det.keys()].map(k=>k/3125).sort((a,b)=>a-b).slice(0,5)};
  }
  return extract();
}

const diagonal = verify(true, 3);
if (diagonal.detLow.some(Boolean) || diagonal.numLow.some(Boolean) ||
    diagonal.residual.m.length || !diagonal.det3.m.length) {
  throw new Error("The diagonal limit identity failed.");
}
console.log("Diagonal coefficient check");
console.log(JSON.stringify(diagonal, null, 2));

const equatorial = verify(false, 46);
if (equatorial.nonzero.length) {
  throw new Error("The equatorial quadratic identity failed.");
}
console.log("Equatorial identity: all Taylor coefficients through t^46 vanish.");