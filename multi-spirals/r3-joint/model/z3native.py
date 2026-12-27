import ctypes as c
z=c.CDLL('/lib/x86_64-linux-gnu/libz3.so.4')
z.Z3_mk_config.restype=c.c_void_p
z.Z3_mk_context.argtypes=[c.c_void_p];z.Z3_mk_context.restype=c.c_void_p
z.Z3_del_config.argtypes=[c.c_void_p]
z.Z3_del_context.argtypes=[c.c_void_p]
z.Z3_eval_smtlib2_string.argtypes=[c.c_void_p,c.c_char_p];z.Z3_eval_smtlib2_string.restype=c.c_char_p
def solve(s):
 cfg=z.Z3_mk_config();ctx=z.Z3_mk_context(cfg);z.Z3_del_config(cfg)
 try:return z.Z3_eval_smtlib2_string(ctx,s.encode()).decode()
 finally:z.Z3_del_context(ctx)
if __name__=='__main__':print(solve('(set-logic QF_LIA) (declare-const x Int) (assert (> x 99)) (check-sat) (get-value (x))'))
