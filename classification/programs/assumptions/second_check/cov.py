V="RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"
# heading after k steps; V displacement and footprint modulo wall translation
D=[(0,1),(1,0),(0,-1),(-1,0)]
for h0 in range(4):
    x=y=0;h=h0;F={(0,0)}
    for c in V:
        h=(h+(1 if c=='R' else 3))%4; x+=D[h][0]; y+=D[h][1]; F.add((x,y))
    dx,dy=x,y
    # right normal
    n=(dy//4,-dx//4); d=(dx//4,dy//4)
    # coordinates (across=right normal, along=d)
    S={((a*n[0]+b*n[1]),(a*d[0]+b*d[1])%4) for a,b in F}
    U={(a%2,(b-(a-a%2))%4) for a,b in S}   # quotient by translation (across +2, along +2) and (0,4)
    print('start heading',h0,'disp',(dx,dy),'across range',sorted({a for a,b in S}),'covered classes',len(U),'of 8')
