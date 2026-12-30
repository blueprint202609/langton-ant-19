from splice import seeds
with open('seeds.txt','w') as f:
    for rows in seeds():
        f.write(' '.join(f'{w} {x} {y}' for w,x,y in rows)+'\n')
