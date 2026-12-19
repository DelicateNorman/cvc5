; komm test_code_properties.py:108
(set-logic QF_S)
(declare-const x String)
(assert (str.in_re x (re.+ (re.union (str.to_re "a") (str.to_re "b") (str.to_re "c") (str.to_re "d")))))
(assert (= (str.replace_all (str.replace_all (str.replace_all (str.replace_all x "a" "0") "b" "0100110") "c" "") "d" "111") (str.replace_all (str.replace_all (str.replace_all (str.replace_all x "a" "") "b" "") "c" "1001100") "d" "1110")))
(check-sat)
