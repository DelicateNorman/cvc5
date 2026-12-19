; komm test_code_properties.py:183
(set-logic QF_S)
(declare-const x String)
(assert (str.in_re x (re.+ (re.union (str.to_re "a") (str.to_re "b") (str.to_re "c")))))
(assert (= (str.replace_all (str.replace_all (str.replace_all x "a" "0") "b" "01001100110") "c" "") (str.replace_all (str.replace_all (str.replace_all x "a" "") "b" "") "c" "10011001100")))
(check-sat)
