// CGP search for a small AND/OR/NOT fan-in-2 circuit representing a 32x32 bipartite graph
// on one-hot inputs (wire u<32: left u, wire 32+v: right v). 1024 points = 16 x u64.
// usage: cgp <init circuit> <seed> <outdir> [iters] [maxnodes]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
typedef unsigned long long u64;
static int MONO=0;
static int E[64][2]; static int NE=0;
#define NI 8
#define W 4
#define MAXG 400
static const unsigned ROWS[32]={0xf2bc7573,0x59092a9d,0xc443c8c2,0x1d58483a,0x1b7982bb,0xa8882290,0x74d0fd25,0x00041402,0x6879a8a5,0xd65a6f1a,0x7455fba3,0x24508c1a,0x3050a010,0x68658ad5,0x10a00735,0x5e55690e,0x6ab804a4,0x00b01458,0xf447af40,0x00b07351,0xa88c2290,0x40d9d7bc,0x40241486,0x54058082,0x6891afb9,0x50ddf79e,0x553080be,0x28c180f8,0x6ac8ae9e,0xa6860e80,0x20508c18,0x10f01050};
static u64 inv[NI][W], tgt[W], ONES[W];
typedef struct { int G, out; unsigned char op[MAXG]; short a[MAXG], b[MAXG]; } Circ;
static u64 val[NI+MAXG][W];
static u64 rs;
static inline u64 rnd(void){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
static inline int rndn(int n){ return (int)(rnd()%(u64)n); }
static int active(const Circ*c, unsigned char*act){
  memset(act,0,c->G); int n=0;
  if(c->out<NI) return 0;
  act[c->out-NI]=1;
  for(int i=c->G-1;i>=0;i--) if(act[i]){ n++;
    int x=c->a[i]; if(x>=NI) act[x-NI]=1;
    if(c->op[i]!=2){ x=c->b[i]; if(x>=NI) act[x-NI]=1; } }
  return n;
}
static int evalc(const Circ*c, int*nact){
  unsigned char act[MAXG]; *nact=active(c,act);
  for(int i=0;i<c->G;i++) if(act[i]){
    u64*r=val[NI+i],*x=val[c->a[i]],*y=val[c->b[i]];
    switch(c->op[i]){
      case 0: for(int w=0;w<W;w++) r[w]=x[w]&y[w]; break;
      case 1: for(int w=0;w<W;w++) r[w]=x[w]|y[w]; break;
      default: for(int w=0;w<W;w++) r[w]=~x[w]; break; }
  }
  int e=0; u64*o=val[c->out];
  for(int w=0;w<W;w++) e+=__builtin_popcountll((o[w]^tgt[w]));
  return e;
}
static void save(const Circ*c,const char*dir,int nact,int seed){
  unsigned char act[MAXG]; active(c,act); int map[NI+MAXG]; for(int i=0;i<NI;i++) map[i]=i;
  int k=0; for(int i=0;i<c->G;i++) if(act[i]) map[NI+i]=NI+k++;
  char fn[512]; snprintf(fn,sizeof fn,"%s/sol_%d_%d.txt",dir,nact,seed);
  FILE*f=fopen(fn,"w"); fprintf(f,"%d %d\n",k,map[c->out]);
  for(int i=0;i<c->G;i++) if(act[i]) fprintf(f,"%d %d %d\n",c->op[i],map[c->a[i]],c->op[i]==2?map[c->a[i]]:map[c->b[i]]);
  fclose(f);
}
static void mutate(Circ*c){
  int m=1+rndn(3);
  unsigned char act[MAXG]; active(c,act);
  for(int t=0;t<m;t++){
    if(rndn(50)==0){ c->out=NI+rndn(c->G); continue; }
    int i;
    if(rndn(2)){ do i=rndn(c->G); while(!act[i]); } else i=rndn(c->G);
    int r=rndn(3);
    if(r==0) c->op[i]=rndn(MONO?2:3);
    else if(r==1) c->a[i]=rndn(NI+i);
    else c->b[i]=rndn(NI+i);
  }
}
int main(int argc,char**argv){
  if(argc<4){fprintf(stderr,"usage\n");return 1;}
  int seed=atoi(argv[2]); MONO=1;
  { char*ev=getenv("EDGES"); char*p=ev; while(p&&*p){ int a=strtol(p,&p,10); p++; int b=strtol(p,&p,10); E[NE][0]=a; E[NE][1]=b; NE++; if(*p==',') p++; } }
  int TARGET=getenv("TARGET")?atoi(getenv("TARGET")):0; const char*dir=argv[3];
  long long iters=argc>4?atoll(argv[4]):2000000000LL; int maxn=argc>5?atoi(argv[5]):0;
  rs=0x9E3779B97F4A7C15ULL*(seed+1);
  for(int w=0;w<W;w++) ONES[w]=~0ULL;
  memset(inv,0,sizeof inv); memset(tgt,0,sizeof tgt);
  
  for(int r=0;r<256;r++){ for(int i=0;i<8;i++) if(r>>i&1) inv[i][r/64]|=1ULL<<(r%64);
    int fv=0; for(int e=0;e<NE;e++) if((r>>E[e][0]&1)&&(r>>E[e][1]&1)) fv=1;
    if(fv) tgt[r/64]|=1ULL<<(r%64); }
  for(int i=0;i<NI;i++) memcpy(val[i],inv[i],sizeof inv[i]);
  Circ par; memset(&par,0,sizeof par);
  if(argv[1][0]=='-'){ par.G=0; par.out=NI; }
  else { FILE*f=fopen(argv[1],"r"); int g,o; if(fscanf(f,"%d %d",&g,&o)!=2) return 1;
  par.G=g; par.out=o;
  for(int i=0;i<g;i++){int op,a,b; if(fscanf(f,"%d %d %d",&op,&a,&b)!=3) return 1; par.op[i]=op; par.a[i]=a; par.b[i]=b;}
  fclose(f); }
  if(maxn>par.G){ // pad with random nodes
    for(int i=par.G;i<maxn;i++){ par.op[i]=rndn(MONO?2:3); par.a[i]=rndn(NI+i); par.b[i]=rndn(NI+i);} par.G=maxn; }
  int pa, pe=evalc(&par,&pa), best=pa;
  fprintf(stderr,"seed %d start err %d act %d nodes %d\n",seed,pe,pa,par.G);
  Circ ch, bestc=par; int lam=4;
  time_t t0=time(0), last=t0;
  for(long long it=0;it<iters;it++){
    Circ bc; int be=1<<30, ba=1<<30;
    for(int l=0;l<lam;l++){
      ch=par; mutate(&ch); int ca, ce=evalc(&ch,&ca);
      if(ce<be || (ce==be && ca<=ba)){ be=ce; ba=ca; bc=ch; }
    }
    if(be<pe || (be==pe && ba<=pa)){ par=bc; pe=be; pa=ba;
      if(pe==0 && pa<best){ best=pa; bestc=par; save(&par,dir,pa,seed);
        fprintf(stderr,"seed %d it %lld new best %d (%lds)\n",seed,it,pa,(long)(time(0)-t0)); fflush(stderr); if(pa<=TARGET) return 0;} }
    if((it&0xfffff)==0 && time(0)-last>=600){ last=time(0); fprintf(stderr,"seed %d it %lld err %d act %d best %d\n",seed,it,pe,pa,best); fflush(stderr);}
  }
  return 0;
}
