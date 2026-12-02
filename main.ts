import{mkdirSync,readdirSync,readFileSync,writeFileSync}from'node:fs';
import{join}from'node:path';
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
let W,H,R,C;
const E=new Int16Array(81),F=new Int16Array(81),FW=new Uint8Array(6561),BW=new Uint8Array(6642),CE=new Uint8Array(80),FM=new Int16Array(81);
const rb=new Int8Array(80),ro=new Int8Array(80),cb=new Int8Array(80),co=new Int8Array(80);
const WF=new Float64Array(6561),WB=new Float64Array(6642),PQ=new Float64Array(81),PE=new Float64Array(81),DF=new Float64Array(81);
function sl(a,c,o){
const L=a.length,k=c.length,A=L+1,B2=L+2;
for(let i=0;i<L;i++){E[i+1]=E[i]+(a[i]===2);F[i+1]=F[i]+(a[i]===1);}
const e=(x,y)=>E[y]===E[x],f=(x,y)=>F[y]===F[x];
for(let i=0;i<=L;i++)FW[i]=f(0,i)?1:0;
for(let j=1;j<=k;j++)FW[j*A]=0;
for(let j=1;j<=k;j++){const n=c[j-1];
for(let i=1;i<=L;i++){let v=FW[j*A+i-1]&&a[i-1]!==1;const s=i-n;
if(!v&&s>=0&&e(s,i))v=j===1?FW[s]:s>=1&&a[s-1]!==1&&FW[(j-1)*A+s-1];
FW[j*A+i]=v?1:0;}}
if(!FW[k*A+L])return false;
for(let i=0;i<=L;i++)BW[k*B2+i]=f(i,L)?1:0;
for(let j=0;j<k;j++)BW[j*B2+L]=0;
for(let j=k-1;j>=0;j--){const n=c[j];
for(let i=L-1;i>=0;i--){let v=a[i]!==1&&BW[j*B2+i+1];const q=i+n;
if(!v&&q<=L&&e(i,q))v=j===k-1?BW[k*B2+q]:q<L&&a[q]!==1&&BW[(j+1)*B2+q+1];
BW[j*B2+i]=v?1:0;}}
for(let x=0;x<L;x++)CE[x]=0;
for(let x=0;x<L;x++)if(a[x]!==1)for(let j=0;j<=k;j++)if(FW[j*A+x]&&BW[j*B2+x+1]){CE[x]=1;break;}
for(let i=0;i<=L;i++)FM[i]=0;
for(let j=0;j<k;j++){const n=c[j];
for(let s=0;s+n<=L;s++){if(!e(s,s+n))continue;
if(!(j===0?FW[s]:s>=1&&a[s-1]!==1&&FW[j*A+s-1]))continue;
const q=s+n;
if(j===k-1?BW[k*B2+q]:q<L&&a[q]!==1&&BW[(j+1)*B2+q+1]){FM[s]++;FM[q]--;}}}
let r=0;
for(let x=0;x<L;x++){r+=FM[x];const d=r>0,g=CE[x]===1;
if(!d&&!g)return false;
o[x]=d?(g?0:1):2;}
return true;}
function pr(g,dR,dC){
const rD=dR||new Uint8Array(H).fill(1),cD=dC||new Uint8Array(W).fill(1);
for(;;){let ch=false;
for(let y=0;y<H;y++){if(!rD[y])continue;rD[y]=0;
for(let x=0;x<W;x++)rb[x]=g[y*W+x];
if(!sl(rb.subarray(0,W),R[y],ro))return'contra';
for(let x=0;x<W;x++)if(ro[x]!==rb[x]){g[y*W+x]=ro[x];cD[x]=1;ch=true;}}
for(let x=0;x<W;x++){if(!cD[x])continue;cD[x]=0;
for(let y=0;y<H;y++)cb[y]=g[y*W+x];
if(!sl(cb.subarray(0,H),C[x],co))return'contra';
for(let y=0;y<H;y++)if(co[y]!==cb[y]){g[y*W+x]=co[y];rD[y]=1;ch=true;}}
if(!ch)break;}
for(let i=0;i<g.length;i++)if(g[i]===0)return'stuck';
return'solved';}
function tr(g,cell,v){
const h=g.slice();h[cell]=v;
const dR=new Uint8Array(H),dC=new Uint8Array(W);
dR[(cell/W)|0]=1;dC[cell%W]=1;
return{grid:h,status:pr(h,dR,dC)};}
function lm(q,c,msg){
const L=q.length,k=c.length,A=L+1,B2=L+2,EP=1e-9;
PQ[0]=1;PE[0]=1;
for(let i=0;i<L;i++){PQ[i+1]=PQ[i]*q[i];PE[i+1]=PE[i]*(1-q[i]);}
for(let i=0;i<=L;i++)WF[i]=PE[i];
for(let j=1;j<=k;j++)WF[j*A]=0;
for(let j=1;j<=k;j++){const n=c[j-1];
for(let i=1;i<=L;i++){let v=WF[j*A+i-1]*(1-q[i-1]);const s=i-n;
if(s>=0){const p=PQ[i]/PQ[s];
if(s===0)v+=WF[(j-1)*A]*p;else v+=WF[(j-1)*A+s-1]*(1-q[s-1])*p;}
WF[j*A+i]=v;}}
const Z=WF[k*A+L];
if(!(Z>0)||!isFinite(Z))return false;
for(let i=0;i<=L;i++)WB[k*B2+i]=PE[L]/PE[i];
for(let j=0;j<k;j++)WB[j*B2+L]=0;
for(let j=k-1;j>=0;j--){const n=c[j];
for(let i=L-1;i>=0;i--){let v=WB[j*B2+i+1]*(1-q[i]);const e=i+n;
if(e<=L){const p=PQ[e]/PQ[i];
if(j===k-1)v+=p*(PE[L]/PE[e]);else if(e<L)v+=p*(1-q[e])*WB[(j+1)*B2+e+1];}
WB[j*B2+i]=v;}}
for(let i=0;i<=L;i++)DF[i]=0;
for(let j=0;j<k;j++){const n=c[j];
for(let s=0;s+n<=L;s++){const e=s+n,p=PQ[e]/PQ[s];
const l=s===0?WF[j*A]:WF[j*A+s-1]*(1-q[s-1]);
let r;
if(j===k-1)r=PE[L]/PE[e];else if(e<L)r=(1-q[e])*WB[(j+1)*B2+e+1];else continue;
const v=l*p*r;
if(v>0&&isFinite(v)){DF[s]+=v;DF[e]-=v;}}}
let run=0;
for(let i=0;i<L;i++){run+=DF[i];
const fc=run/q[i],ec=(Z-run)/(1-q[i]);
msg[i]=fc+ec>0?fc/(fc+ec):0.5;}
return true;}
function bp(g,n){
const N=W*H,EP=1e-9;
const cl=v=>Math.min(1-EP,Math.max(EP,v));
let mR=new Float64Array(N).fill(0.5),mC=new Float64Array(N).fill(0.5);
const nR=new Float64Array(N),nC=new Float64Array(N);
const q=new Float64Array(80),msg=new Float64Array(80);
for(let it=0;it<n;it++){
for(let y=0;y<H;y++){for(let x=0;x<W;x++)q[x]=g[y*W+x]===1?1-EP:g[y*W+x]===2?EP:cl(mC[y*W+x]);
if(lm(q.subarray(0,W),R[y],msg))for(let x=0;x<W;x++)nR[y*W+x]=msg[x];
else for(let x=0;x<W;x++)nR[y*W+x]=0.5;}
for(let x=0;x<W;x++){for(let y=0;y<H;y++)q[y]=g[y*W+x]===1?1-EP:g[y*W+x]===2?EP:cl(mR[y*W+x]);
if(lm(q.subarray(0,H),C[x],msg))for(let y=0;y<H;y++)nC[y*W+x]=msg[y];
else for(let y=0;y<H;y++)nC[y*W+x]=0.5;}
for(let i=0;i<N;i++){mR[i]=0.5*mR[i]+0.5*nR[i];mC[i]=0.5*mC[i]+0.5*nC[i];}}
const bel=new Float64Array(N);
for(let i=0;i<N;i++){if(g[i]!==0){bel[i]=g[i]===1?1:0;continue;}
const a=mR[i],b=mC[i],num=a*b,den=num+(1-a)*(1-b);
bel[i]=den>0?num/den:0.5;}
return bel;}
const unk=g=>{let u=0;for(let i=0;i<g.length;i++)if(g[i]===0)u++;return u;};
function solve(){
let g=new Int8Array(W*H);
if(pr(g)==='solved')return g;
const init=g.slice();
for(const BI of[25,60,40,10]){
g=init.slice();
const st=[];
let fx=0,jm=0,sv=false,gu=false;
const bj=C0=>{
for(const v of[1,2]){
for(let a=0;a<8;a++){
if(++jm>50)return false;
const pk=k=>k===0?init:st[k-1].post;
const Tv=k=>tr(pk(k),C0,v).status==='contra';
if(!Tv(st.length))break;
let lo=0,hi=st.length;
while(lo<hi){const m=(lo+hi)>>1;if(Tv(m))hi=m;else lo=m+1;}
const k=lo;
if(k===0)break;
const tp=st[k-1];st.length=k-1;g=tp.snap;
const r=tr(g,tp.cell,3-tp.val);
if(r.status==='solved'){g=r.grid;sv=true;return true;}
if(r.status==='stuck'){st.push({cell:tp.cell,val:3-tp.val,snap:tp.snap,post:r.grid});g=r.grid;return true;}}}
while(st.length>0){
if(++jm>50)return false;
const tp=st.pop();g=tp.snap;
const r=tr(g,tp.cell,3-tp.val);
if(r.status==='solved'){g=r.grid;sv=true;return true;}
if(r.status==='stuck'){st.push({cell:tp.cell,val:3-tp.val,snap:tp.snap,post:r.grid});g=r.grid;return true;}}
return false;};
let bel=bp(g,BI),od=[],sb=0;
const rb2=()=>{
bel=bp(g,BI);od=[];
for(let i=0;i<g.length;i++)if(g[i]===0)od.push(i);
od.sort((a,b)=>Math.abs(bel[b]-0.5)-Math.abs(bel[a]-0.5));
sb=0;};
rb2();
while(!sv&&!gu){
if(unk(g)===0){sv=true;break;}
if(fx>3000){gu=true;break;}
if(od.length===0||sb>=300){rb2();if(od.length===0)break;}
const cell=od.shift();
if(g[cell]!==0)continue;
const bv=bel[cell]>0.5?1:2;
const sn=g.slice();
const a=tr(g,cell,bv);
if(a.status==='solved'){g=a.grid;sv=true;break;}
if(a.status==='stuck'){st.push({cell,val:bv,snap:sn,post:a.grid});g=a.grid;fx++;sb++;continue;}
const b=tr(g,cell,3-bv);
if(b.status==='solved'){g=b.grid;sv=true;break;}
if(b.status==='stuck'){st.push({cell,val:3-bv,snap:sn,post:b.grid});g=b.grid;fx++;sb++;continue;}
if(!bj(cell)){gu=true;break;}
if(sv)break;}
if(sv)return g;}
return g;}
for(const id of readdirSync(I).sort()){
const t=readFileSync(join(I,id,'puzzle.txt'),'utf8').trim().split('\n');
[W,H]=t[0].split(' ').map(Number);
const cl=l=>(l.trim()==='0'?[]:l.trim().split(' ').map(Number));
R=t.slice(1,1+H).map(cl);
C=t.slice(1+H,1+H+W).map(cl);
let grid;
try{grid=solve();}catch{grid=new Int8Array(W*H).fill(2);}
const out=[];
for(let y=0;y<H;y++){let s='';
for(let x=0;x<W;x++)s+=grid[y*W+x]===1?'#':'.';
out.push(s);}
mkdirSync(join(O,id),{recursive:true});
writeFileSync(join(O,id,'solution.txt'),out.join('\n')+'\n');}
