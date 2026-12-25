import IpLayer.Lemmas.V6.Base.ForUs6Loop
import IpLayer.Top.Routed.FirstHop6
import IpLayer.Top.Routed.Reasons6

/-! # Why no ICMPv6 error message goes

Each way in which `v6.report` leaves no message is one of the reasons of `QuietError6`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

open scoped Classical in
/-- What `v6.report` shows when it owes nothing about the packet `p` (`v6_report_spec_3`) is a reason of the rules. -/
theorem QuietError6.of_report {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4}
    {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {q : Whole.State}
    (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (now : U64) {cast : fictionet_interface_packets.LinkCast}
    {p : List UInt8} (long : 40 ≤ p.length) {source : U128} (from_ : source.val = v6Src p) {some_ : U128 → Prop}
    {plain same full_ : Prop}
    (silent : v6Src p = 0 ∨ v6Src p = 1 ∨ v6IsMulticast (v6Src p) = true ∨
      ((v6IsMulticast (v6Dst p) = true ∨ cast ≠ .Unicast) ∧ plain) ∨ (e6 = [] ∧ same) ∨
      (∃ src : U128, src.val = v6Src p ∧ hop6Of (router6 c r6 source now) e6 src = none ∧ some_ src) ∨
      (s.host.icmp.len.val = s.host.icmp.count.val ∧ full_) ∨
      ¬ Icmp6RateLimited 9 1 ((q.errors6 ++ [now.val]).map (· / 100))) :
    QuietError6 (hostOf c e4 e6 g4 g6) r4 r6 q now.val p (cast != .Unicast) := by
  rcases silent with zero | one | many | ⟨many, -⟩ | ⟨rfl, -⟩ | ⟨src, value, noHop, -⟩ | ⟨full, -⟩ | rate
  · exact .inl (.inr (.inr (.inr (.inl zero))))
  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, one⟩))))))
  · exact .inl (.inr (.inr (.inr (.inr (.inl many)))))
  · exact .inl (.inr (.inr (.inl ⟨rfl, many.imp_right fun other => by simpa using other⟩)))
  · exact .inr (.inr (.inr (.inr (no_own_unicast6 c e4 g4 g6))))
  · obtain rfl : src = source := UScalar.eq_of_val_eq (value.trans from_.symm)
    have never := inv.paths.no_ordered_hop6 (inv.longest6 src now) noHop e4 r4 g4 g6 (destination6 p) 0
    rw [from_, ← source6_eq p long] at never
    exact .inr (.inr (.inr (.inl never)))
  · exact .inr (.inr (.inl (by rw [inv.ringFrozen, inv.owed.frames_len, full])))
  · exact .inr (.inl rate)

#print axioms QuietError6.of_report

end IpLayerTop
