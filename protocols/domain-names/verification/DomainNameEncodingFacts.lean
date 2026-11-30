module

public import DomainNames.Facts.Part

@[expose] public section

namespace DomainNameEncodingFacts

def encoded (n : DomainNames.Name) : Wire.Bytes :=
  (n.map (fun l => Wire.byte l.length :: l)).flatten

theorem encoded_nil : encoded [] = [] := rfl

theorem encoded_cons (l : DomainNames.Label) (n : DomainNames.Name) :
    encoded (l :: n) = (Wire.byte l.length :: l) ++ encoded n := rfl

theorem encoded_wire_length (n : DomainNames.Name) :
    (encoded n).length + 1 = DomainNames.wireLength n := by
  simp [encoded, DomainNames.wireLength, List.length_flatten, Function.comp_def,
    Nat.add_comm]

end DomainNameEncodingFacts
