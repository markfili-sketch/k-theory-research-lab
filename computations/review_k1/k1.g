# GL_n(R)^ab for small finite commutative local rings R versus R^x, by permutation action on R^n.
# Ring = list of elements with add/mul given on coefficient vectors.
MkRing:=function(els,add,mul,one,zero) return rec(els:=els,add:=add,mul:=mul,one:=one,zero:=zero); end;
Zn:=n->MkRing([0..n-1],function(a,b) return (a+b) mod n;end,function(a,b) return (a*b) mod n;end,1,0);
# F_p[monomials] with multiplication table T[i][j] = index of product monomial, or 0
Alg:=function(p,T) local d,e1; d:=Length(T); e1:=List([1..d],i->0); e1[1]:=1;
 return MkRing(List(Tuples([0..p-1],d)),function(a,b) return List([1..d],i->(a[i]+b[i]) mod p);end,
 function(a,b) local c,i,j; c:=List([1..d],i->0);
  for i in [1..d] do for j in [1..d] do if T[i][j]>0 then c[T[i][j]]:=(c[T[i][j]]+a[i]*b[j]) mod p; fi; od; od; return c; end,e1,List([1..d],i->0)); end;
TestR:=function(name,R,n) local V,act,gens,i,j,c,u,un,G,U,a,b,ap;
 V:=List(Tuples(R.els,n)); Sort(V); un:=Filtered(R.els,x->ForAny(R.els,y->R.mul(x,y)=R.one));
 act:=f->PermList(List(V,v->PositionSorted(V,f(v)))); gens:=[];
 for i in [1..n] do for j in [1..n] do if i<>j then for c in R.els do if c<>R.zero then
  Add(gens,act(function(v) local w; w:=ShallowCopy(v); w[i]:=R.add(v[i],R.mul(c,v[j])); return w; end)); fi; od; fi; od; od;
 for u in un do Add(gens,act(function(v) local w; w:=ShallowCopy(v); w[1]:=R.mul(u,v[1]); return w; end)); od;
 G:=Group(gens); 
 U:=Group(Concatenation([()],List(un,u->PermList(List(R.els,x->Position(R.els,R.mul(u,x)))))));
 a:=AbelianInvariants(G); b:=AbelianInvariants(U);
 Print(name," n=",n," |GL|=",Size(G)," GL^ab=",a," units=",b," ",a=b,"\n"); end;
eps:=[[1,2],[2,0]]; cub:=[[1,2,3],[2,3,0],[3,0,0]]; two:=[[1,2,3],[2,0,0],[3,0,0]];
TestR("Z/4",Zn(4),3); TestR("Z/8",Zn(8),3); TestR("Z/9",Zn(9),2); TestR("Z/12",Zn(12),3);
TestR("F2[e]",Alg(2,eps),3); TestR("F3[e]",Alg(3,eps),2); TestR("F5[e]",Alg(5,eps),2);
TestR("F2[x]/x^3",Alg(2,cub),3); TestR("F3[x]/x^3",Alg(3,cub),2); TestR("F2[x,y]/m^2",Alg(2,two),3);
QUIT;
