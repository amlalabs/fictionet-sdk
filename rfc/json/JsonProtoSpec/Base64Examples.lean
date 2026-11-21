module

import all JsonProtoSpec.Base64

namespace JsonProtoSpec.Base64

/- States no RFC rule: test helper: the code points of an ASCII string. -/
private def ascii (text : String) : List Nat := text.toList.map Char.toNat

-- RFC 7515 Appendix C.
example : encode [3, 236, 255, 224, 193] = ascii "A-z_4ME" := by decide +kernel
example : decode (ascii "A-z_4ME") = some [3, 236, 255, 224, 193] := by decide +kernel

example : decode [] = some [] := by decide +kernel
example : decode (ascii "A") = none := by decide +kernel
example : decode (ascii "Zg==") = none := by decide +kernel
example : decode (ascii "Zg\r\n") = none := by decide +kernel
example : decode (ascii "Zm9vZh") = none := by decide +kernel
example : decode (ascii "Zm9vZm9") = none := by decide +kernel

end JsonProtoSpec.Base64
