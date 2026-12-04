import TcpSerialEquivalence
import TcpProtoSpec.Progress
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopHandshakeReclaim

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveReopenRfc

theorem uint32_sub_add_eq_sub_sub (a b c : UInt32) : a - (b + c) = a - b - c := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  simp only [UInt32.toBitVec_sub, UInt32.toBitVec_add, BitVec.toNat_sub, BitVec.toNat_add]
  have := a.toBitVec.isLt; have := b.toBitVec.isLt; have := c.toBitVec.isLt
  omega

theorem uint32_add_sub_cancel_right (a b : UInt32) : a + b - b = a := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  simp only [UInt32.toBitVec_sub, UInt32.toBitVec_add, BitVec.toNat_sub, BitVec.toNat_add]
  have := a.toBitVec.isLt; have := b.toBitVec.isLt
  omega

theorem uint32_add_sub_cancel_left (a b : UInt32) : a + b - a = b := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  simp only [UInt32.toBitVec_sub, UInt32.toBitVec_add, BitVec.toNat_sub, BitVec.toNat_add]
  have := a.toBitVec.isLt; have := b.toBitVec.isLt
  omega

theorem uint32_add_sub_assoc (a b c : UInt32) : a + (b - c) = a + b - c := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  simp only [UInt32.toBitVec_sub, UInt32.toBitVec_add, BitVec.toNat_sub, BitVec.toNat_add]
  have := a.toBitVec.isLt; have := b.toBitVec.isLt; have := c.toBitVec.isLt
  omega

theorem uint32_eq_of_sub_toNat_eq_zero {a b : UInt32} (h : (b - a).toNat = 0) : a = b := by
  have hba : b - a = 0 :=
    UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)
  calc a = 0 + a := (UInt32.zero_add a).symm
    _ = (b - a) + a := by rw [hba]
    _ = b := UInt32.sub_add_cancel b a

theorem withPrefix_take_snoc (p : List Event) (k : Nat) (e : Event)
    (hk : p[k]? = some e) : (p.take k, e) ∈ withPrefix p := by
  suffices ∀ acc xs j, xs[j]? = some e → (acc ++ xs.take j, e) ∈ withPrefixAux acc xs from
    this [] p k hk
  intro acc xs
  induction xs generalizing acc with
  | nil => intro _ h; cases h
  | cons a rest ih =>
    intro j hj
    cases j with
    | zero => simp at hj; subst hj; simp [withPrefixAux]
    | succ j' =>
      simp only [List.getElem?_cons_succ] at hj
      simp only [withPrefixAux, List.mem_cons, List.take_succ_cons]
      right; simpa [List.append_assoc] using ih (acc ++ [a]) j' hj

/-! ## `ValidTraceUntimed` and `EndpointTraceUntimed` on the ended `TIME-WAIT` incarnation -/

theorem acksSpent_snoc_received (a : Agreed) (p : List Event) (r : Rx) :
    acksSpent a (p ++ [.received r]) = acksSpent a p := by
  unfold acksSpent
  rw [withPrefix_snoc, List.filter_append]
  simp

theorem peerSyn_snoc_reopen (p : List Event) (r : Rx) (hreop : r.d.action = .reopen) :
    peerSyn (p ++ [.received r]) = peerSyn p := by
  unfold peerSyn
  rw [show rxs (p ++ [.received r]) = rxs p ++ [r] by simp [rxs, List.filterMap_append, Event.rx?]]
  rw [List.find?_append]
  cases h : (rxs p).find? (fun x => x.seg.isSyn && x.d.action == .process) with
  | some _ => rfl
  | none => simp [hreop]

theorem peerSyns_snoc_reopen (p : List Event) (r : Rx) (hreop : r.d.action = .reopen) :
    peerSyns (p ++ [.received r]) = peerSyns p := by
  unfold peerSyns
  have hrxs : rxs (p ++ [.received r]) = rxs p ++ [r] := by
    simp [rxs, List.filterMap_append, Event.rx?]
  have hsyn : (rxs (p ++ [.received r])).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) =
      (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) := by
    rw [hrxs, List.find?_append]
    cases (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) with
    | some _ => rfl
    | none => simp [hreop]
  have hcsa : crossingSynAck p r = false := by
    apply crossingSynAck_false_of_tests
    unfold crossingSynAckTests
    cases (txs p).find? (·.seg.isInitialSyn) <;> cases (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) <;>
      simp [hreop]
  have hsynAck : (withPrefix (p ++ [.received r])).findSome? (fun pe =>
      match pe.2 with
      | .received r =>
        if r.seg.isSynAck && (r.d.action == .process || crossingSynAck pe.1 r) then some r.seg else none
      | _ => none) =
      (withPrefix p).findSome? (fun pe =>
      match pe.2 with
      | .received r =>
        if r.seg.isSynAck && (r.d.action == .process || crossingSynAck pe.1 r) then some r.seg else none
      | _ => none) := by
    rw [withPrefix_snoc, List.findSome?_append]
    cases (withPrefix p).findSome? _ with
    | some _ => rfl
    | none => simp [hreop, hcsa]
  dsimp only
  rw [hsyn]
  have hlist :
      [(rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) |>.map (·.seg),
       (withPrefix (p ++ [.received r])).findSome? (fun pe =>
        match pe.2 with
        | .received r =>
          if r.seg.isSynAck && (r.d.action == .process || crossingSynAck pe.1 r) then some r.seg else none
        | _ => none)] =
      [(rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) |>.map (·.seg),
       (withPrefix p).findSome? (fun pe =>
        match pe.2 with
        | .received r =>
          if r.seg.isSynAck && (r.d.action == .process || crossingSynAck pe.1 r) then some r.seg else none
        | _ => none)] := by rw [hsynAck]
  exact congrArg (List.filterMap id) hlist

theorem sndState_snoc_reopen (a : Agreed) (p : List Event) (x : Rx) (hreop : x.d.action = .reopen) :
    sndState a (p ++ [.received x]) = sndState a p := by
  unfold sndState
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  unfold sndStep
  simp [hreop]

theorem take_snoc_le {α : Type} (l : List α) (e : α) {k : Nat} (hk : k ≤ l.length) :
    (l ++ [e]).take k = l.take k :=
  List.take_append_of_le_length hk

theorem reactionEnd_snoc_local {M : Type} (tr : List (Entry M)) (e : Entry M)
    (hnr : e.isReaction = false) {i : Nat} (hi : i < tr.length) :
    reactionEnd (tr ++ [e]) i = reactionEnd tr i :=
  TcpLayerTopDataRfc.reactionEnd_snoc_nonReaction tr e i hi hnr

theorem getElem?_snoc_lt_local {α : Type} {l : List α} {x : α} {k : Nat} (hk : k < l.length) :
    (l ++ [x])[k]? = l[k]? := List.getElem?_append_left hk

theorem lt_of_getElem?_snoc_ne_local {α : Type} {l : List α} {x y : α} {k : Nat}
    (hk : (l ++ [x])[k]? = some y) (hne : y ≠ x) : k < l.length := by
  have hlt : k < (l ++ [x]).length := (List.getElem?_eq_some_iff.mp hk).1
  simp only [List.length_append, List.length_singleton] at hlt
  by_contra hge
  have hkeq : k = l.length := by omega
  subst hkeq; simp at hk; exact hne hk.symm

theorem settings_prefix_protocol {Message : Type} (a : Agreed) (tr : List (Entry Message))
    (hsettings : ∀ e ∈ tr, e.setting = true) :
    proj tr = [] ∧ lossEpisode a tr = (none, none) ∧ tr.any Entry.abortCall = false := by
  induction tr using List.reverseRecOn with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | append_singleton tr e ih =>
    have hprev : ∀ x ∈ tr, x.setting = true :=
      fun x hx => hsettings x (List.mem_append_left _ hx)
    obtain ⟨hproj, hloss, habort⟩ := ih hprev
    have he := hsettings e (List.mem_append_right _ List.mem_cons_self)
    cases e with
    | user t c =>
      constructor
      · rw [HostCalls.Uniq.proj_append, hproj]
        cases c <;> simp [proj, Entry.event?, Entry.setting, UserCall.isSetting] at he ⊢
      · constructor
        · unfold lossEpisode at hloss ⊢
          rw [TcpLayerUser.prefixes_snoc, List.foldl_append, hloss]
          rfl
        · cases c <;> simp [List.any_append, Entry.setting, UserCall.isSetting,
            Entry.abortCall, habort] at he ⊢
    | _ => simp [Entry.setting] at he

theorem openedActively_of_settings {M : Type} (tr : List (Entry M))
    (hsettings : ∀ e ∈ tr, e.setting = true) : openedActively tr = false := by
  induction tr with
  | nil => rfl
  | cons e es ih =>
    have he := hsettings e List.mem_cons_self
    have previous := ih (fun e member => hsettings e (List.mem_cons_of_mem _ member))
    unfold openedActively at previous ⊢
    rw [show e :: es = [e] ++ es from rfl, lastCall_append]
    cases e with
    | user t c =>
      cases c <;> first
      | simpa [lastCall] using previous
      | exact False.elim (Bool.noConfusion he)
    | _ => exact False.elim (Bool.noConfusion he)

theorem entries_settingsCarried {M : Type} (l : List (Ev M)) :
    entries (settingsCarried l) = (entries l).filter Entry.setting := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    cases e with
    | entry en =>
      cases he : en.setting <;>
        simp [settingsCarried, entries, Ev.setting, he] at ih ⊢
      all_goals rw [ih]
    | _ => simpa [settingsCarried, entries, Ev.setting, Entry.setting] using ih

theorem reopenCarried_entries {M : Type} (old : List (Ev M)) (y : Rx) (m : RecvMore) :
    entries (reopenCarried old y m) = (entries old).filter Entry.setting ++ [.received y m] := by
  rw [reopenCarried, HostCalls.Uniq.entries_append, entries_settingsCarried]
  rfl

theorem reopenCarried_entry {M : Type} (old : List (Ev M)) (y : Rx) (m : RecvMore)
    {e : Entry M} (member : e ∈ entries (reopenCarried old y m)) :
    e.setting = true ∨ e = .received y m := by
  rw [reopenCarried_entries] at member
  simp only [List.mem_append, List.mem_singleton] at member
  exact member.elim (fun h => Or.inl (List.mem_filter.mp h).2) Or.inr

theorem reopenCarried_calls {M : Type} (old : List (Ev M)) (y : Rx) (m : RecvMore) :
    (entries (reopenCarried old y m)).any Entry.abortCall = false ∧
    openedPassively (entries (reopenCarried old y m)) = false ∧
    listening (entries (reopenCarried old y m)) = false := by
  let opens : UserCall → Option Bool := fun
    | .openPassive _ => some true
    | .openActive .. => some false
    | _ => none
  let tr := entries (reopenCarried old y m)
  have members : ∀ e ∈ tr, e.setting = true ∨ e = .received y m :=
    fun _ => reopenCarried_entry old y m
  have observe : ∀ es : List (Entry M), (∀ e ∈ es, e.setting = true ∨ e = .received y m) →
      es.any Entry.abortCall = false ∧ lastCall es opens = none := by
    intro es quiet
    induction es with
    | nil => exact ⟨rfl, rfl⟩
    | cons e tail ih =>
      have previous := ih (fun e he => quiet e (List.mem_cons_of_mem _ he))
      have entryQuiet : e.abortCall = false ∧ lastCall [e] opens = none := by
        rcases quiet e List.mem_cons_self with setting | rfl
        · cases e with
          | user _ call => cases call <;> first | exact ⟨rfl, rfl⟩ | cases setting
          | _ => cases setting
        · exact ⟨rfl, rfl⟩
      change (e.abortCall || tail.any Entry.abortCall) = false ∧ lastCall ([e] ++ tail) opens = none
      rw [entryQuiet.1, previous.1, lastCall_append, previous.2, entryQuiet.2]
      decide
  obtain ⟨abort, openRead⟩ := observe tr members
  refine ⟨abort, ?_, ?_⟩
  · change (lastCall tr opens == some true) = false
    rw [openRead]
    rfl
  · unfold listening
    change ((lastCall tr opens == some true) && _ && _ && _) = false
    rw [openRead]
    rfl

theorem reopenCarried_transport {M : Type}
    (old : List (Ev M)) (y : Rx) (m : RecvMore) (p : RtoProfile) (a : Agreed) :
    let tr := entries (reopenCarried old y m)
    sendStream tr = [] ∧ urgentEndOffset tr = none ∧
      rtoAfter p a tr = { estimate := none, rto := p.initial, backoffs := 0, shortSyn := false } ∧
      receivedStream tr = [] ∧ sentNew a tr = 0 := by
  let seed : RtoState := { estimate := none, rto := p.initial, backoffs := 0, shortSyn := false }
  let urgent : Option Nat → List (Entry M) × Entry M → Option Nat := fun acc pe =>
    match pe.2 with
    | .user _ (.send d true _) => some (written pe.1 + d.length)
    | _ => acc
  let sent : List (Entry M) × Entry M → Nat := fun pe => match pe.2 with
    | .sent x _ => newOctets a (proj pe.1) x.seg
    | _ => 0
  change sendStream (entries (reopenCarried old y m)) = [] ∧
    (prefixes (entries (reopenCarried old y m))).foldl urgent none = none ∧
    (prefixes (entries (reopenCarried old y m))).foldl (rtoStep p a) seed = seed ∧
    receivedStream (entries (reopenCarried old y m)) = [] ∧
    ((prefixes (entries (reopenCarried old y m))).map sent).sum = 0
  have neutral (pre : List (Entry M)) (e : Entry M)
      (quiet : e.setting = true ∨ e = .received y m) :
      sendStream [e] = [] ∧ urgent none (pre, e) = none ∧ rtoStep p a seed (pre, e) = seed ∧
      receivedStream [e] = [] ∧ sent (pre, e) = 0 := by
    rcases quiet with hs | rfl
    · cases e with
      | user _ call => cases call <;> first | exact ⟨rfl, rfl, rfl, rfl, rfl⟩ | cases hs
      | _ => cases hs
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have collect (es : List (Entry M)) (quiet : ∀ e ∈ es, e.setting = true ∨ e = .received y m) :
      ∀ pre, sendStream es = [] ∧ (prefixesAux pre es).foldl urgent none = none ∧
        (prefixesAux pre es).foldl (rtoStep p a) seed = seed ∧
        receivedStream es = [] ∧ ((prefixesAux pre es).map sent).sum = 0 := by
    induction es with
    | nil => intro _; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | cons e es ih =>
      intro pre
      have previous := ih (fun e he => quiet e (List.mem_cons_of_mem _ he)) (pre ++ [e])
      have current := neutral pre e (quiet e List.mem_cons_self)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have joined : sendStream ([e] ++ es) = sendStream [e] ++ sendStream es := by
          unfold sendStream
          rw [List.filterMap_append, List.flatten_append]
        change sendStream ([e] ++ es) = []
        simp only [joined, current.1, previous.1, List.nil_append]
      · simp only [prefixesAux, List.foldl_cons, current.2.1, previous.2.1]
      · simp only [prefixesAux, List.foldl_cons, current.2.2.1, previous.2.2.1]
      · have joined : receivedStream ([e] ++ es) = receivedStream [e] ++ receivedStream es := by
          unfold receivedStream
          rw [List.filterMap_append, List.flatten_append]
        change receivedStream ([e] ++ es) = []
        simp only [joined, current.2.2.2.1, previous.2.2.2.1, List.nil_append]
      · simp only [prefixesAux, List.map_cons, List.sum_cons, current.2.2.2.2,
          previous.2.2.2.2, Nat.zero_add]
  exact collect _ (fun _ => reopenCarried_entry old y m) []

#print axioms TcpLayerTopCloseArriveReopenRfc.reopenCarried_calls
#print axioms TcpLayerTopCloseArriveReopenRfc.reopenCarried_transport

end TcpLayerTopCloseArriveReopenRfc
