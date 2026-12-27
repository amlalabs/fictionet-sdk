import StackProofs.Top.Glue.PollUdpColdWildcardManyPullQuietFrame
import StackProofs.Top.Glue.PollUdpColdWildcardManySizePop

/-! # Frames for sending a queued cold UDP wildcard

- `ColdWildcardManyBody.with_selection`: the sender selection changes, and the
  phases that depend on it;
- `ColdWildcardManyBody.tracked_head`: the native first entry of the row of a
  wildcard tracked at index 0;
- `coldWildcardAfterDrops_head`: the tracked list once that entry left. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

/-- The wildcard after the first entry of row `i` left: one place nearer the
front on that row, unchanged on any other. -/
def ColdWildcardTracked.behindHead (i : Usize) (t : ColdWildcardTracked) : ColdWildcardTracked :=
  if t.occ.slot = i then { t with pos := t.pos - 1 } else t

theorem ColdWildcardTracked.behindHead_slot (i : Usize) (t : ColdWildcardTracked) :
    (t.behindHead i).occ = t.occ := by
  unfold ColdWildcardTracked.behindHead; split <;> rfl

/-- `t'` is the same queued wildcard as `t`, in a phase with the same check. -/
structure ColdWildcardTracked.SameEntry (t t' : ColdWildcardTracked) : Prop where
  occ : t'.occ = t.occ
  pos : t'.pos = t.pos
  check : t'.phase.queuedCheck = t.phase.queuedCheck

theorem ColdWildcardTracked.SameEntry.refl (t : ColdWildcardTracked) : t.SameEntry t := ⟨rfl, rfl, rfl⟩

theorem coldWildcardAt_same {tracked tracked' : List ColdWildcardTracked}
    (same_ : List.Forall₂ ColdWildcardTracked.SameEntry tracked tracked') (i : Usize) (k : Nat) :
    coldWildcardAt tracked' i k = coldWildcardAt tracked i k := by
  induction same_ with
  | nil => rfl
  | cons h _ ih =>
    unfold coldWildcardAt at ih ⊢
    rw [List.any_cons, List.any_cons, ih, h.occ, h.pos]

theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (all : List.Forall₂ R xs ys) : ∀ b ∈ ys, ∃ a ∈ xs, R a b := by
  induction all with
  | nil => simp
  | cons h _ ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨a, ha, r⟩ := ih b hb; exact ⟨a, List.mem_cons_of_mem _ ha, r⟩

theorem coldWildcard_ordered_same {tracked tracked' : List ColdWildcardTracked}
    (same_ : List.Forall₂ ColdWildcardTracked.SameEntry tracked tracked')
    (ordered : tracked.Pairwise fun a b => a.occ.slot = b.occ.slot → a.pos < b.pos) :
    tracked'.Pairwise fun a b => a.occ.slot = b.occ.slot → a.pos < b.pos := by
  induction same_ with
  | nil => exact .nil
  | cons h rest ih =>
    obtain ⟨first, later⟩ := List.pairwise_cons.mp ordered
    refine List.pairwise_cons.mpr ⟨fun b hb hSlot => ?_, ih later⟩
    obtain ⟨a, ha, r⟩ := forall₂_mem_right rest b hb
    rw [h.pos, r.pos]
    exact first a ha (by rw [← h.occ, ← r.occ]; exact hSlot)

/-- With the wildcard `t` at the front of its row, every other one on that row
is behind it. -/
theorem coldWildcard_behind_head {before after : List ColdWildcardTracked} {t : ColdWildcardTracked}
    (ordered : (before ++ t :: after).Pairwise fun a b => a.occ.slot = b.occ.slot → a.pos < b.pos)
    (head : t.pos = 0) : ∀ w ∈ before ++ after, w.occ.slot = t.occ.slot → 0 < w.pos := by
  obtain ⟨_, right, cross⟩ := List.pairwise_append.mp ordered
  intro w hw hSlot
  rcases List.mem_append.mp hw with h | h
  · have := cross w h t List.mem_cons_self hSlot; omega
  · have := (List.pairwise_cons.mp right).1 w h hSlot.symm; omega

/-- Taking the first entry of the row of `t`, which is `t`, off the tracked list. -/
theorem coldWildcardAfterDrops_head {before after : List ColdWildcardTracked} {t : ColdWildcardTracked}
    (ordered : (before ++ t :: after).Pairwise fun a b => a.occ.slot = b.occ.slot → a.pos < b.pos)
    (head : t.pos = 0) :
    coldWildcardAfterDrops (coldWildcardOneGone t.occ.slot) (before ++ t :: after) =
      (before ++ after).map (·.behindHead t.occ.slot) := by
  have behind := coldWildcard_behind_head ordered head
  have others : ∀ ws : List ColdWildcardTracked, (∀ w ∈ ws, w.occ.slot = t.occ.slot → 0 < w.pos) →
      coldWildcardAfterDrops (coldWildcardOneGone t.occ.slot) ws = ws.map (·.behindHead t.occ.slot) := by
    intro ws hws
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      have rest := ih fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have pos := hws w List.mem_cons_self
      unfold coldWildcardAfterDrops at rest ⊢
      rw [List.filterMap_cons, rest, List.map_cons]
      unfold ColdWildcardTracked.behindHead coldWildcardOneGone
      by_cases h : w.occ.slot = t.occ.slot
      · have := pos h; simp [h, show ¬ w.pos < 1 by omega]
      · simp [h]
  have hB := others before fun w hw => behind w (List.mem_append_left _ hw)
  have hA := others after fun w hw => behind w (List.mem_append_right _ hw)
  unfold coldWildcardAfterDrops at hB hA ⊢
  rw [List.filterMap_append, List.filterMap_cons, hB, hA, List.map_append]
  simp [coldWildcardOneGone, head]

section ColdWildcardManyEgressState

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsEgs (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Frame for a step that changes the sender selection and the phases that
depend on it. The caller states the new phases. -/
theorem ColdWildcardManyBody.with_selection {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {s : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked tracked' : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {chosen turn : Usize}
    (b : ColdWildcardManyBody mem c s q ups n tagged tracked refusal)
    (same_ : List.Forall₂ ColdWildcardTracked.SameEntry tracked tracked')
    (queuedPhase : ∀ t ∈ tracked', t.QueuedPhase c chosen s.send_error) :
    ColdWildcardManyBody mem c { s with chosen := chosen, turn := turn } q ups n tagged tracked' refusal := by
  have at_ := coldWildcardAt_same same_
  exact
    { b with
      report := b.report
      ordered := coldWildcard_ordered_same same_ b.ordered
      queuedPhase := queuedPhase
      present := fun t ht =>
        let ⟨t0, h0, r⟩ := forall₂_mem_right same_ t ht
        by rw [r.occ]; exact b.present t0 h0
      heads := fun i sock hi hR hLen => by rw [at_]; exact b.heads i sock hi hR hLen
      fifo := fun i sock hi hR => by
        obtain ⟨handle, rx, es, met, pay, tx⟩ := b.fifo i sock hi hR
        refine ⟨handle, rx, es, met, pay, tx.view, tx.cap, fun t ht hSlot => ?_, ?_⟩
        · obtain ⟨t0, h0, r⟩ := forall₂_mem_right same_ t ht
          rw [r.occ, r.pos, r.check]
          exact tx.wildcards t0 h0 (by rw [← r.occ]; exact hSlot)
        · rw [coldWildcardOrdinaryFrom_congr fun j _ _ => at_ i j]; exact tx.ordinary
      tailsReady := fun i p hp => b.tailsReady i p (by rw [← at_ i 0]; exact hp) }

/-- The first entry of the row of a wildcard tracked at index 0. -/
theorem ColdWildcardManyBody.tracked_head {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {s : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {t : ColdWildcardTracked} {check : SourceCheck}
    (b : ColdWildcardManyBody mem c s q ups n tagged tracked refusal) (hMem : t ∈ tracked)
    (head : t.pos = 0) (queued : t.phase.queuedCheck = some check) :
    ∃ sock m rest met, ∃ pay : Slice U8,
      (uRowsEgs mem).row s.rows t.occ.slot = ok (some sock) ∧ sock.wait_v6 = .None ∧
      ColdWildcardManyTxQueue mem c q.udp.host.ports q.udp.host.bootstrap tracked t.occ.slot sock.tx
        (pendingAtRow t.occ.slot tagged) (m :: rest) met pay ∧ ColdWildcardEntryMatch t.occ check pay.val m := by
  obtain ⟨lt, sock, hRow⟩ := b.present t hMem
  obtain ⟨es, met, pay, tx⟩ := (b.fifo _ sock lt hRow).tx
  obtain ⟨m, check', hGet, hCheck, entry⟩ := tx.wildcards t hMem rfl
  obtain rfl := Option.some.inj (hCheck.symm.trans queued)
  rw [head] at hGet
  cases es with
  | nil => cases hGet
  | cons m0 rest =>
    obtain rfl := Option.some.inj hGet
    have view := tx.view
    have hLen : sock.tx.len ≠ 0#usize := fun h0 => by
      have := view.len; rw [h0] at this; simp at this
    have wait := b.heads _ sock lt hRow hLen
    rw [ite_eq_left (coldWildcardAt_iff.mpr ⟨t, hMem, rfl, head⟩)] at wait
    exact ⟨sock, _, rest, met, pay, hRow, wait, tx, entry⟩

end ColdWildcardManyEgressState

#print axioms ColdWildcardManyBody.with_selection
#print axioms coldWildcardAfterDrops_head
#print axioms ColdWildcardManyBody.tracked_head

end StackGlue.Poll
