// 固定寄存器和控制。动态分配只模拟两栈的实际容量。
#include <stdint.h>
#include <stdbool.h>
#include <assert.h>
#include <stdlib.h>
typedef uint16_t limb;
typedef enum {N,P,C,T,HALF,U,V,K,R,F,A,B,Q,H,X,Y,Z,M,D,W,COUNT} Reg;
typedef struct {limb bits[COUNT];} Row;
typedef struct {unsigned char *bits;int n;} Tape;
typedef struct {bool neg,zero,odd;} Flags;
static Tape *a,*b;
static uint64_t ticks,scans;
enum {width=16*COUNT};
static void push(Tape *v,Row x){
    for(int j=0;j<COUNT;j++)
        for(int i=0;i<16;i++){
            v->bits[v->n++]=(x.bits[j]>>i)&1;
            ++ticks;
        }
}
static Row pop(Tape *v){
    Row x={0};
    for(int j=COUNT-1;j>=0;j--)
        for(int i=15;i>=0;i--){
            x.bits[j]|=(limb)v->bits[--v->n]<<i;
            ++ticks;
        }
    return x;
}
// 每个循环头的非空测试与首位弹出合并，结束时再空弹一次。
static Flags alu(Reg dst,Reg x,int f,Reg y,int g,int c,int h){
    ++scans;
    int carry=c;
    limb top=0;
    while(a->n){
        Row w=pop(a);
        int t=carry+f*w.bits[x]+g*w.bits[y];
        w.bits[dst]=top=(limb)t;
        carry=(t-(int)top)/65536;
        push(b,w);
    }
    ++ticks;
    Flags z={(bool)(top>>15),true,false};
    limb old=z.neg?65535:0;
    while(b->n){
        Row w=pop(b);
        limb v=w.bits[dst];
        w.bits[dst]=(limb)((((uint32_t)old<<16)|v)>>h);
        old=v;
        z.zero &= w.bits[dst]==0;
        z.odd=w.bits[dst]&1;
        push(a,w);
    }
    ++ticks;
    return z;
}
Flags cp(Reg d,Reg x,int h){return alu(d,x,1,N,0,0,h);}
Flags val(Reg d,int c){return alu(d,N,0,N,0,c,0);}
Flags cmp(Reg x,Reg y){return alu(W,x,1,y,-1,0,0);}
// 乘法只在非负参数上调用，平方允许先取绝对值。
void mul(Reg d,Reg x,Reg y){
    if(cp(X,x,0).neg)alu(X,x,-1,0,0,0,0);
    Flags f=cp(Y,y,0);
    if(f.neg)f=alu(Y,y,-1,0,0,0,0);
    val(Z,0);
    while(!f.zero){
        if(f.odd)alu(Z,Z,1,X,1,0,0);
        alu(X,X,2,0,0,0,0);
        f=cp(Y,Y,1);
    }
    cp(d,Z,0);
}
void root(Reg d,Reg x){
    cp(X,x,0);
    val(Y,1);val(Z,0);
    while(!cmp(X,Y).neg) alu(Y,Y,4,0,0,0,0);
    for(;;){
        alu(W,Z,1,Y,1,0,0);
        if(!alu(W,X,1,W,-1,0,0).neg){
            cp(X,W,0);
            alu(Z,Z,1,Y,2,0,1);
        }else cp(Z,Z,1);
        if(cp(Y,Y,2).zero)break;
    }
    cp(d,Z,0);
}
// 返回正的有符号代表且严格小于 n 时才做试除。
bool divides(){
    if(cp(W,F,0).neg)return false;
    Flags f=alu(W,F,1,N,0,-1,0);
    if(f.neg||f.zero||!cmp(F,N).neg)return false;
    cp(X,N,0);cp(Y,F,0);
    while(!cmp(X,Y).neg)alu(Y,Y,2,0,0,0,0);
    while(!cmp(Y,F).neg){
        if(!alu(W,X,1,Y,-1,0,0).neg)cp(X,W,0);
        cp(Y,Y,1);
    }
    return cp(W,X,0).zero;
}
void shrink(Reg d,Reg x){
    cp(d,x,0);cp(H,P,0);
    while(!alu(W,H,1,N,0,-2,0).neg){cp(d,d,1);cp(H,H,1);}
}
void digit(Reg d){
    alu(A,T,1,HALF,1,0,0);
    shrink(Q,A);
    mul(B,P,Q);
    alu(d,T,1,B,-1,0,0);
    cp(T,Q,0);
}
bool candidate(){
    if(cp(W,K,0).neg||cp(W,R,0).neg)return false;
    mul(A,P,K);alu(A,A,1,N,0,1,0);
    mul(B,P,A);mul(F,B,R);alu(F,F,1,N,0,1,0);
    return divides();
}
// 中间猜测按字宽环绕也无妨。只有独立整除成功才能进入拒绝出口。
int run(void){
    Flags f=alu(C,N,1,N,0,-1,0);
    if(f.zero||f.neg||f.odd)return -1;
    val(P,1);
    while(!f.odd){f=cp(C,C,1);alu(P,P,2,0,0,0,0);}
    cp(HALF,P,1);alu(C,C,1,N,0,-1,0);
    if(cmp(C,P).neg)return -1;
    shrink(T,C);digit(U);digit(V);
    mul(A,U,U);
    if(!alu(D,A,1,V,-2,0,0).neg){
        root(B,D);alu(K,U,1,B,1,0,1);
        if(!alu(D,K,4,U,-4,1,0).neg){
            root(B,D);alu(R,B,1,N,0,3,1);
            if(candidate())return 0;
        }
    }
    for(int r=1;r<=4;r++){
        alu(A,U,1,N,0,-r*r,0);
        alu(B,U,r,V,-1,r*r*(r-1),0);
        mul(M,A,A);
        if(alu(D,M,1,B,4,0,0).neg)continue;
        root(B,D);alu(K,A,1,B,1,0,1);val(R,r);
        if(candidate())return r;
    }
    return -1;
}

int simulate(int size, const unsigned char *bits, limb *factor, uint64_t *clock, int coins, int certSize, const unsigned char *cert){
    Tape first={calloc(size/16+3,width),0},second={calloc(size/16+3,width),0};
    a=&first;b=&second;ticks=scans=0;
    Row w={0};int i=0;
    for(int j=0;j<size;j++){
        ++ticks;
        w.bits[N]|=((limb)bits[j])<<i;
        if(++i==16){push(b,w);w=(Row){0};i=0;}
    }
    ++ticks;
    if(i) push(b,w);
    push(b,(Row){0});
    while(b->n)push(a,pop(b));
    ++ticks;
    clock[0]=ticks;
    int branch=run();
    clock[1]=scans;clock[2]=ticks;
    assert(!b->n&&ticks==clock[0]+(4*a->n+2)*scans);
    if(branch>=0){
        if(!coins){
            // 验证端再读一次证书。三种读数都转拒绝停机。
            ++ticks;
            clock[4]=certSize?cert[0]+1:0;
        }
        ++ticks;
    }
    clock[3]=ticks;
    // 只在模拟结束后交给独立程序复核，分流不读外部结果。
    for(int j=0;j<a->n/width;j++)
        for(int i=0;i<16;i++)factor[j]|=(limb)a->bits[a->n-(j+1)*width+16*F+i]<<i;
    free(a->bits);free(b->bits);
    return branch;
}
