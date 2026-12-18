; COMMAND-LINE: --incremental --strings-residual --check-proofs --proof-check=lazy --check-proofs-complete --no-proof-allow-trust --proof-granularity=dsl-rewrite
; EXPECT: sat
; EXPECT: unsat
; EXPECT: unsat
; EXPECT: sat
; EXPECT: unsat
; EXPECT: sat
; EXPECT: sat
; EXPECT: sat
; EXPECT: unsat
; EXPECT: sat
(set-logic QF_S)
(declare-const x String)
(declare-const y String)
(assert (str.in_re x (re.* (str.to_re "a"))))
(check-sat)
(push 1)
(assert (str.in_re y (re.* (str.to_re "a"))))
(push 1)
(assert (not (= (str.++ x y) (str.++ y x))))
(check-sat)
(check-sat)
(pop 2)
(check-sat)
(check-sat-assuming ((str.in_re y (re.* (str.to_re "a")))
                     (not (= (str.++ x y) (str.++ y x)))))
(check-sat-assuming ((= x "a") (= y "b")
                     (not (= (str.++ x y) (str.++ y x)))))
(check-sat)
(reset-assertions)
(declare-const x String)
(declare-const y String)
(assert (= x "b"))
(assert (str.in_re x (re.* (str.to_re "b"))))
(check-sat)
(push 1)
(assert (str.in_re y (re.* (str.to_re "b"))))
(assert (not (= (str.++ x y) (str.++ y x))))
(check-sat)
(pop 1)
(check-sat)
