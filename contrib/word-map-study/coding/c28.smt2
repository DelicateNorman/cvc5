; komm test_code_properties.py:177
(set-logic QF_S)
(declare-const x String)
(assert (str.in_re x (re.+ (str.to_re "a"))))
(assert (= (str.replace_all x "a" "0") (str.replace_all x "a" "")))
(check-sat)
