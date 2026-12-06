import FictionetEngineDns
import Dns.Facts.ProtoSpec
import DnsEngine.Lemmas.Names.NameValid
import DnsEngine.Lemmas.Names.Zones
import DnsEngine.Effect.Responder.Names.StrictlyBelow
import DnsEngine.Lemmas.Responder.Names.Order

/-! # `strictly_below` against `rfc/dns`

`strictly_below_rfc`: `responder::names::strictly_below` on two valid
uncompressed names is `Name.AtOrBelow` without `Name.Equiv` (the test RFC
6672 3.2 step 3c and `Zone.DnameMatch` make of a DNAME's owner). It reads the
call through `strictly_below_effect` and the label counts and the below test
through their RFC lemmas. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResponderNames

/-- `strictly_below` reads two valid names in place: the first is at or below
the second and not the same name. -/
theorem strictly_below_rfc (x y : Slice Std.U8) (a b : Std.Usize)
    (n1 n2 : Dns.Name) (r1 r2 : Dns.Bytes)
    (hv1 : Dns.Name.Valid n1) (hv2 : Dns.Name.Valid n2)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = Dns.Name.flat n1 ++ r1)
    (hy : (y.val.drop b.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = Dns.Name.flat n2 ++ r2) :
    ∃ res, responder.names.strictly_below x a y b = ok res ∧
      (res = true ↔ Dns.Name.AtOrBelow n1 n2 ∧ ¬ Dns.Name.Equiv n1 n2) := by
  obtain ⟨mine, hmine, hminev⟩ := DnsEngineNames.zones_labels_rfc x a n1 r1 hv1 hx
  obtain ⟨theirs, htheirs, htheirsv⟩ := DnsEngineNames.zones_labels_rfc y b n2 r2 hv2 hy
  by_cases hle : mine.val ≤ theirs.val
  · refine ⟨false,
      (DnsEffect.Responder.Names.strictly_below_effect x a y b false).mpr (.notMore hmine htheirs hle), ?_⟩
    have hlev : n1.length ≤ n2.length := by omega
    constructor
    · intro hf; cases hf
    · rintro ⟨hab, hne⟩
      exact (hne (atOrBelow_equiv_of_length hab (by have := atOrBelow_length hab; omega))).elim
  · have hlt : n2.length < n1.length := by omega
    obtain ⟨res, hres, hiff⟩ := DnsEngineNames.zones_below_rfc x y a b n1 n2 r1 r2 hv1 hv2 hx hy
    refine ⟨res,
      (DnsEffect.Responder.Names.strictly_below_effect x a y b res).mpr
        (.more hmine htheirs (by omega) hres), ?_⟩
    rw [hiff]
    constructor
    · intro hab
      exact ⟨hab, fun he => by have := equiv_length he; omega⟩
    · exact fun h => h.1

end DnsResponderNames
