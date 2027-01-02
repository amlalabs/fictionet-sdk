import IpLayer.Top.Routed.ReportRoom

/-! # When a report finds its place without a drop

The room check of a report drops messages only from a full queue whose first message does not fit its path (`RoomOrFits`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {g4 : List U32} {g6 : List U128} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} {now : U64}

/-- The queue has a place free, or the first message `owed` fits its path at the host's clock. -/
def RoomOrFits (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (owed : List StackBoundary.Frame) : Prop :=
  host.icmp.len.val < host.icmp.most.val ∨
    ∀ f rest, owed = f :: rest → FitsPath6 mem host f ∨ f.bytes.length ≤ 1280

/-- A message that fits its path as the host reads it is not too long by the rules, when their estimates are as old as the
host's clock. -/
theorem RoutedInv.fits_record (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q)
    (aged : s.host.has_pmtu6 = true → q.aged = s.host.now.val) {f : StackBoundary.Frame} (fits : FitsPath6 mem s.host f) :
    outgrown (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths f = false := by
  unfold outgrown
  by_cases six : 40 ≤ f.bytes.length ∧ byteAt f.bytes 0 / 16 = 6
  · rw [decide_eq_true six, Bool.true_and, decide_eq_false_iff_not]
    obtain ⟨destination, _, to_, read, within⟩ := fits six.1 six.2
    have least : 68 ≤ c.mtu.val := by have := inv.cfgOk.mtu_ge; split_ifs at this <;> omega
    obtain ⟨_, again, limit⟩ := IpLayerSend.payload_max6_read mem _ _ _ _ _ s q inv.pmtu inv.pmax least s.host.now aged
      destination (source6 f.bytes) (trafficClass6 f.bytes)
    cases Library.ok_inj (read.symm.trans again)
    rw [← to_] at limit
    exact Nat.not_lt.mpr ((within.trans_eq limit).trans (Nat.min_le_right _ _))
  · simp [six]

/-- So it is of a message that fits its path or is no longer than the least link of IPv6. -/
theorem RoutedInv.owed_fits (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q)
    (aged : s.host.has_pmtu6 = true → q.aged = s.host.now.val) {f : StackBoundary.Frame} (owed : f ∈ q.owed)
    (fits : FitsPath6 mem s.host f ∨ f.bytes.length ≤ 1280) :
    outgrown (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths f = false := by
  rcases fits with fits | short
  · exact inv.fits_record aged fits
  · have small := IpLayerSend.fitsCurrentLink6 (q := q) (k := Whole.key6 f.bytes) rfl inv.paths.learned
      (le_min (inv.owedWire f owed).1 short) inv.pmax.mtu6_floor inv.pmax.mtu6_le
    unfold outgrown
    rw [decide_eq_false (Nat.not_lt.mpr small), Bool.and_false]

private theorem first_goes {big : StackBoundary.Frame → Prop} {owed goes left : List StackBoundary.Frame}
    (drops : WholeDrops big owed goes left) (some_ : goes ≠ []) : ∃ f rest, owed = f :: rest ∧ big f := by
  cases drops with
  | nil => exact absurd rfl some_
  | cons here _ => exact ⟨_, _, rfl, here⟩

/-- A queue whose first message fits is as it was. -/
private theorem RoutedInv.settles_still (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q)
    (fits : ∀ f rest, q.owed = f :: rest → FitsPath6 mem s.host f ∨ f.bytes.length ≤ 1280)
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (run : Host.settle_owed mem s.host s.host.now = ok host) : host = s.host := by
  -- The same call, read from the state whose estimates are aged to the clock, has the limits the host reads.
  obtain ⟨_, _, qa, _, aged, shape⟩ := inv.age inv.agedLe le_rfl
  obtain ⟨_, _, _, again⟩ := aged.settles s.host.now
  cases Library.ok_inj (again.run.symm.trans run)
  refine (again.clock.resolve_right fun ⟨some_, _⟩ => ?_).2
  obtain ⟨f, rest, first, long⟩ := first_goes again.went some_
  suffices fitting : outgrown (qa.cfg6 (hostOf c e4 e6 g4 g6)) qa.paths f = false by cases fitting.symm.trans long
  exact aged.owed_fits (fun _ => by rw [shape]) (by rw [first]; exact List.mem_cons_self)
    (fits f rest ((show q.owed = qa.owed by rw [shape]).trans first))

/-- **The room check of a report drops nothing** when the queue has a place free or its first message fits. -/
theorem RoutedInv.room_none (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (clock : now = s.host.now) {t : Nat} {room : Bool}
    {settled : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {left : Whole.State} {drops : List StackBoundary.Frame}
    (post : ReportRoomPost mem (hostOf c e4 e6 g4 g6) s.host q now t room settled left drops)
    (fits : RoomOrFits mem s.host q.owed) : drops = [] := by
  subst clock
  obtain rfl : settled = s.host := by
    have run := post.run
    rw [IpEffect.place_for_answer_eq] at run
    obtain ⟨_, checked, out⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj out
    split at checked
    · rename_i full
      exact fits.elim (fun space => absurd space (Nat.not_lt.mpr full)) (inv.settles_still · checked)
    · exact (Library.ok_inj checked).symm
  have few := post.went.length
  rw [inv.owed.unique post.owes] at few
  exact List.length_eq_zero_iff.mp (by omega)

theorem _root_.IpLayerFrontFitting.ReportPrefix.none_went {ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {t : Nat}
    {left : Whole.State} {drops : List StackBoundary.Frame}
    (prefix_ : ReportPrefix mem (hostOf c e4 e6 g4 g6) s.host q now t ring left drops)
    (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (clock : now = s.host.now)
    (fits : RoomOrFits mem s.host q.owed) : drops = [] := by
  cases prefix_ with
  | unneeded => rfl
  | checked post => exact inv.room_none clock post fits

end IpLayerTop
