import IpLayer.Lemmas.V6.Base.ForUs6Loop
import IpLayer.Lemmas.V6.Send.V6ReportParts
import IpLayer.Top.Routed.FirstHop6
import IpLayer.Top.Routed.Reasons6

/-! # Why no ICMPv6 error message goes

Each way in which `v6.report` leaves no message is one of the reasons of `QuietError6`. A message that it loses to the memory has none
(`Tells6.due`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

open scoped Classical in
/-- What `v6.report` shows when it owes nothing about the packet `p` (`v6_report_spec_3`) is a reason of the rules. -/
theorem QuietError6.of_report {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
    {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {q : Whole.State}
    (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (now : U64) {cast : fictionet_interface_packets.LinkCast}
    {p : List UInt8} (long : 40 ≤ p.length) {source : U128} (from_ : source.val = v6Src p) {some_ : U128 → Prop}
    {plain same waits full_ : Prop}
    (silent : v6Src p = 0 ∨ v6Src p = 1 ∨ v6IsMulticast (v6Src p) = true ∨
      ((v6IsMulticast (v6Dst p) = true ∨ cast ≠ .Unicast) ∧ plain) ∨ (e6.held = [] ∧ same) ∨
      (∃ src : U128, src.val = v6Src p ∧ hop6Of (router6 c r6 source now) e6 src = none ∧ some_ src) ∨
      (waits ∧ s.host.icmp.most.val ≤ s.host.icmp.len.val ∧ full_) ∨
      ¬ Icmp6RateLimited 9 1 ((q.errors6 ++ [now.val]).map (· / 100))) :
    QuietError6 (hostOf c e4 e6 g4 g6) r4 r6 q now.val p (cast != .Unicast) := by
  rcases silent with zero | one | many | ⟨many, -⟩ | ⟨none_, -⟩ | ⟨src, value, noHop, -⟩ | ⟨-, full, -⟩ | rate
  · exact .inl (.inl (.inr (.inr (.inr (.inl zero)))))
  · exact .inl (.inl (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, one⟩)))))))
  · exact .inl (.inl (.inr (.inr (.inr (.inr (.inl many))))))
  · exact .inl (.inl (.inr (.inr (.inl ⟨rfl, many.imp_right fun other => by simpa using other⟩))))
  · exact .inl (.inr (.inr (.inr (no_own_unicast6 c e4 none_ g4 g6))))
  · obtain rfl : src = source := UScalar.eq_of_val_eq (value.trans from_.symm)
    have never := inv.paths.no_ordered_hop6 (selectRoute6_longest _ src now) noHop e4 r4 g4 g6 (destination6 p) 0
    rw [from_, ← source6_eq p long] at never
    exact .inl (.inr (.inr (.inl never)))
  · exact .inr (by rw [inv.ringFrozen, inv.messages]; exact full)
  · exact .inl (.inr (.inl rate))

/-- An error that `v6.report` had a place and a first hop for is due: with no error before it, no reason of the rules holds it back. -/
theorem _root_.IpLayerV6.Tells6.due {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
    {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (entries : r6 ≠ [] → ∀ e ∈ q.paths.routes, e.key.ipv6 = false) {now : U64}
    {cast : fictionet_interface_packets.LinkCast} {rep : v6.Report6} {p : List UInt8} (long : 40 ≤ p.length) {source : U128}
    (from_ : source.val = v6Src p) {destination : Nat}
    (tells : Tells6 e6 (router6 c r6 source now) cast rep (v6Src p) destination) {group : Bool}
    (allowed : ¬ Icmp6ErrorForbidden ⟨p, group, (hostOf c e4 e6 g4 g6).anycast6 (source6 p), false⟩ false) :
    ¬ NoError6 (hostOf c e4 e6 g4 g6) r4 r6 { q with errors6 := [] } now.val p group := by
  rintro (forbidden | rate | noHop | noOwn)
  · exact allowed forbidden
  · exact rate fun _ _ => (List.length_filter_le ..).trans (Nat.le_add_right_of_le (show 1 ≤ 9 by decide))
  · obtain ⟨src, value, hop⟩ := tells.hop
    obtain rfl : src = source := UScalar.eq_of_val_eq (value.trans from_.symm)
    obtain ⟨nh, is⟩ := Option.ne_none_iff_exists'.mp hop
    have first := inv.paths.first_hop6 entries (selectRoute6_longest _ src now) e4 e6 r4 g4 g6 (destination6 p) 0
    rw [is, from_, ← source6_eq p long] at first
    exact noHop ⟨_, first⟩
  · obtain ⟨e, held⟩ := List.exists_mem_of_ne_nil _ tells.held
    refine noOwn ⟨e.address.bv, ?_⟩
    show (hostOf c e4 e6 g4 g6).own6 (natBytes 16 e.address.val) = true
    rw [hostOf_own6]
    simpa only [List.any_eq_true, beq_iff_eq] using ⟨e, held, rfl⟩

end IpLayerTop
