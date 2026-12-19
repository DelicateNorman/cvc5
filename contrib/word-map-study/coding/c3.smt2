; komm test_code_properties.py:24
(set-logic QF_S)
(declare-const x String)
(assert (str.in_re x (re.+ (re.union (str.to_re "a") (str.to_re "b") (str.to_re "c") (str.to_re "d") (str.to_re "e") (str.to_re "f") (str.to_re "g") (str.to_re "h") (str.to_re "i") (str.to_re "j") (str.to_re "k") (str.to_re "l")))))
(assert (= (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all x "a" "0") "b" "010") "c" "") "d" "0100110") "e" "") "f" "01001100110") "g" "") "h" "010011001100110") "i" "") "j" "111") "k" "111") "l" "111") (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all (str.replace_all x "a" "") "b" "") "c" "100") "d" "") "e" "1001100") "f" "") "g" "10011001100") "h" "") "i" "100110011001100") "j" "11101100") "k" "111011001100") "l" "1110110011001100")))
(check-sat)
