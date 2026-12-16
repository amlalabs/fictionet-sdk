import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryRechecked
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryState

/-! # One row's queue after a native source check -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

theorem ExplicitUdpTracked.rechecked_of_checked {c : Cfg} (ok_ : CfgOk c) {t : ExplicitUdpTracked}
    {after : SourceCheck} (checked : ExplicitChecked c t.occ t.check after) :
    (t.rechecked c.s4 c.s6 c.addrs).check = after := by
  change recheckOf t.occ.source t.check (UdpEffect.checkOf c.s4 c.s6 c.addrs t.occ.source) = after
  rcases checked with ⟨host, rfl⟩ | ⟨absent, rfl⟩
  · rw [(checkOf_held_iff_mem_hostAddressesOf ok_ t.occ.nonzero).mpr host, recheckOf_held]
  · rw [(checkOf_unchecked_iff_not_mem_hostAddressesOf ok_ t.occ.nonzero).mpr absent]

/-- The check a native run writes is true of the host it was made at. -/
theorem PublicSourceEntry.rechecked_phase {c c' : Cfg} (ok_ : CfgOk c') (boot : c'.boot = c.boot) {chosen chosen' : Usize}
    {err err' : Option fictionet_interface_datagrams.SendRefusal} {e : PublicSourceEntry}
    (phase : e.QueuedPhase c chosen err) : (e.rechecked c'.s4 c'.s6 c'.addrs).QueuedPhase c' chosen' err' := by
  cases e with
  | wildcard t => exact t.rechecked_queuedPhase c' chosen' err'
  | named t =>
    change ExplicitUdpTracked.QueuedPhase (t.rechecked c'.s4 c'.s6 c'.addrs) c'
    have named : NamedCheck t.check := ExplicitUdpTracked.QueuedPhase.named phase
    unfold ExplicitUdpTracked.QueuedPhase
    by_cases host : toAddress t.occ.source ∈ hostAddressesOf c'
    · rw [t.rechecked_of_checked ok_ (.inl ⟨host, rfl⟩)]; exact host
    · rw [t.rechecked_of_checked ok_ (.inr ⟨host, rfl⟩)]
      have split_ : recheckOf t.occ.source t.check .Unchecked = .Unchecked ∨
          recheckOf t.occ.source t.check .Unchecked = .Withdrawn := by
        rcases named with eq | eq | eq <;> rw [eq] <;> simp only [recheckOf]
        · simp
        all_goals split <;> simp
      rcases split_ with eq | eq <;> rw [eq]
      · trivial
      · exact host
  | bootstrap t => exact boot.trans phase
  | late occ pos =>
    cases occ with
    | wildcard occ => exact (⟨occ, pos, .syncedHeld⟩ : ColdWildcardTracked).rechecked_queuedPhase c' chosen' err'
    | named occ =>
      change ExplicitUdpTracked.QueuedPhase (ExplicitUdpTracked.rechecked c'.s4 c'.s6 c'.addrs ⟨occ, pos, .Held⟩) c'
      unfold ExplicitUdpTracked.QueuedPhase
      by_cases host : toAddress occ.source ∈ hostAddressesOf c'
      · rw [(⟨occ, pos, .Held⟩ : ExplicitUdpTracked).rechecked_of_checked ok_ (.inl ⟨host, rfl⟩)]; exact host
      · rw [(⟨occ, pos, .Held⟩ : ExplicitUdpTracked).rechecked_of_checked ok_ (.inr ⟨host, rfl⟩)]
        have split_ : recheckOf occ.source .Held .Unchecked = .Unchecked ∨
            recheckOf occ.source .Held .Unchecked = .Withdrawn := by
          simp only [recheckOf]; split <;> simp
        rcases split_ with eq | eq <;> simp only [eq]
        exact host
    | bootstrap _ => trivial

theorem PublicSourceEntry.Match.recheck {c c' : Cfg} (ok_ : CfgOk c') {chosen : Usize}
    {err : Option fictionet_interface_datagrams.SendRefusal} {e : PublicSourceEntry} {pay : List U8} {m m' : Meta}
    (phase : e.QueuedPhase c chosen err) (entry : e.Match pay m)
    (checked : QueueRechecked c'.s4 c'.s6 c'.addrs m m') : (e.rechecked c'.s4 c'.s6 c'.addrs).Match pay m' := by
  cases e with
  | wildcard t =>
    obtain ⟨check, queued, entry⟩ := entry
    have old : check = .Unchecked ∨ check = .Held := by
      cases h : t.phase <;> rw [h] at queued <;> cases queued <;> simp
    exact ⟨_, t.rechecked_check c'.s4 c'.s6, (entry.recheck old checked).1⟩
  | named t =>
    obtain ⟨after, moved, entry⟩ :=
      ExplicitUdpEntry.recheck ok_ (ExplicitUdpTracked.QueuedPhase.named phase) entry checked
    change ExplicitUdpEntry t.occ (t.rechecked c'.s4 c'.s6 c'.addrs).check pay m'
    rw [t.rechecked_of_checked ok_ moved]; exact entry
  | bootstrap t =>
    have entry : BootstrapUdpEntry t.occ t.check pay m := entry
    have same_ : m' = m := by
      obtain ⟨rest, kept⟩ := checked
      rcases entry.checkOf with is_ | is_ <;> rw [entry.entryEq, is_] at kept <;>
        rw [rest, kept, ← is_, ← entry.entryEq]
    rw [same_]; exact entry
  | late occ pos =>
    cases occ with
    | wildcard occ =>
      have entry : ColdWildcardEntryMatch occ .Held pay m := entry
      exact ⟨_, (⟨occ, pos, .syncedHeld⟩ : ColdWildcardTracked).rechecked_check c'.s4 c'.s6, (entry.recheck (.inr rfl) checked).1⟩
    | named occ =>
      have entry : ExplicitUdpEntry occ .Held pay m := entry
      obtain ⟨after, moved, entry⟩ := entry.recheck ok_ (.inr (.inl rfl)) checked
      change ExplicitUdpEntry occ (ExplicitUdpTracked.rechecked c'.s4 c'.s6 c'.addrs ⟨occ, pos, .Held⟩).check pay m'
      rw [(⟨occ, pos, .Held⟩ : ExplicitUdpTracked).rechecked_of_checked ok_ moved]; exact entry
    | bootstrap _ => exact False.elim entry

@[simp] theorem PublicSourceEntry.rechecked_slot (s4 : U32) (s6 : U128) (a : UdpEffect.AddressLists)
    (e : PublicSourceEntry) : (e.rechecked s4 s6 a).slot = e.slot := by rcases e with _ | _ | _ | ⟨_ | _ | _, _⟩ <;> rfl

@[simp] theorem PublicSourceEntry.rechecked_pos (s4 : U32) (s6 : U128) (a : UdpEffect.AddressLists)
    (e : PublicSourceEntry) : (e.rechecked s4 s6 a).pos = e.pos := by rcases e with _ | _ | _ | ⟨_ | _ | _, _⟩ <;> rfl

/-- The datagram is the same, whatever its check. -/
@[simp] theorem PublicSourceEntry.rechecked_occ (s4 : U32) (s6 : U128) (a : UdpEffect.AddressLists)
    (e : PublicSourceEntry) : (e.rechecked s4 s6 a).occ = e.occ := by rcases e with _ | _ | _ | ⟨_ | _ | _, _⟩ <;> rfl

theorem publicSourceAt_rechecked (s4 : U32) (s6 : U128) (a : UdpEffect.AddressLists)
    (entries : List PublicSourceEntry) (i : Usize) (k : Nat) :
    publicSourceAt (entries.map (·.rechecked s4 s6 a)) i k = publicSourceAt entries i k := by
  simp [publicSourceAt, Function.comp_def]

/-- A source check makes no entry one from 0.0.0.0. -/
theorem not_bootstrap_rechecked {s4 : U32} {s6 : U128} {a : UdpEffect.AddressLists} {m m' : Meta}
    (family : same_family m.local m.remote = ok true) (checked : QueueRechecked s4 s6 a m m')
    (other : ¬ IsBootstrapMeta m) : ¬ IsBootstrapMeta m' := by
  rintro ⟨port, sc, tos, hop, df, entry, two⟩
  obtain ⟨_, kept⟩ := checked
  revert kept
  cases was : m.entry with
  | Datagram _ _ _ => intro kept; rw [kept] at entry; cases entry
  | Outbound sp before tos' hop' df' =>
    cases before with
    | Unspecified => exact fun _ => other ⟨_, _, _, _, _, was, .inl rfl⟩
    | Revoked => exact fun _ => other ⟨_, _, _, _, _, was, .inr rfl⟩
    | Unchecked | Held | Withdrawn =>
      rintro ⟨now, now_, value⟩
      rw [now_] at entry
      injection entry with _ is_
      have read := value family
      rw [is_] at read
      unfold recheckOf at read
      have plain : UdpEffect.checkOf s4 s6 a m.local = .Unchecked ∨ UdpEffect.checkOf s4 s6 a m.local = .Held := by
        unfold UdpEffect.checkOf; split <;> simp
      rcases plain with plain | plain <;> rw [plain] at read <;>
        simp only at read <;> (try split at read) <;> rcases two with z | z <;> rw [z] at read <;> cases read

theorem publicOrdinaryFrom_forall₂ {r : Meta → Meta → Prop} {es es' : List Meta}
    (related : List.Forall₂ r es es') (entries : List PublicSourceEntry) (i : Usize) (k : Nat) :
    List.Forall₂ r (publicOrdinaryFrom entries i k es) (publicOrdinaryFrom entries i k es') := by
  induction related generalizing k with
  | nil => exact .nil
  | cons head _ ih =>
    have tail := ih (k + 1)
    unfold publicOrdinaryFrom at tail ⊢
    simp only [List.zipIdx_cons, List.filter_cons]
    split
    · exact .cons head tail
    · exact tail

theorem PublicSourceTxQueue.recheck {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr} {c c' : Cfg}
    {ports boots : List Udp.Host.ReceivePort} {entries : List PublicSourceEntry} {i : Usize}
    {q q' : Queue U P} {pending : List Udp.Host.PendingSend} {es es' : List Meta}
    {met met' : Slice Meta} {pay : Slice U8} {chosen : Usize}
    {err : Option fictionet_interface_datagrams.SendRefusal}
    (ok_ : CfgOk c') (boot : c'.boot = c.boot) (cap : c'.cap = c.cap)
    (phases : ∀ e ∈ entries, e.QueuedPhase c chosen err)
    (before : PublicSourceTxQueue mem c ports boots entries i q pending es met pay)
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst q' es' met' pay)
    (checked : List.Forall₂ (QueueRechecked c'.s4 c'.s6 c'.addrs) es es') :
    PublicSourceTxQueue mem c' ports boots (entries.map (·.rechecked c'.s4 c'.s6 c'.addrs)) i q' pending
      es' met' pay := by
  refine ⟨view, cap ▸ before.cap, fun e' he' at_ => ?_, ?_, ?_⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
    rw [PublicSourceEntry.rechecked_slot] at at_
    obtain ⟨m, get, entry⟩ := before.tracked e he at_
    obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp get
    obtain ⟨length, all⟩ := List.forall₂_iff_get.mp checked
    have lt' : e.pos < es'.length := length ▸ lt
    have step : QueueRechecked c'.s4 c'.s6 c'.addrs m es'[e.pos] := by
      have := all e.pos lt lt'
      rwa [List.get_eq_getElem, List.get_eq_getElem, eq] at this
    exact ⟨es'[e.pos], by rw [PublicSourceEntry.rechecked_pos]; exact List.getElem?_eq_getElem lt',
      entry.recheck ok_ (phases e he) step⟩
  · rw [publicOrdinaryFrom_congr fun j _ _ => publicSourceAt_rechecked _ _ _ entries i j]
    have aligned := publicOrdinaryFrom_forall₂ checked entries i 0
    rw [List.forall₂_iff_get]
    refine ⟨aligned.length_eq.symm.trans before.ordinary.length_eq, fun k new pend => ?_⟩
    have old := aligned.length_eq ▸ new
    exact ((List.forall₂_iff_get.mp before.ordinary).2 k old pend).recheck ok_ boot
      ((List.forall₂_iff_get.mp aligned).2 k old new)

  · intro m' hm'
    rw [publicOrdinaryFrom_congr fun j _ _ => publicSourceAt_rechecked _ _ _ entries i j] at hm'
    obtain ⟨k, lt, rfl⟩ := List.getElem_of_mem hm'
    have aligned := List.forall₂_iff_get.mp (publicOrdinaryFrom_forall₂ checked entries i 0)
    have step := aligned.2 k (aligned.1 ▸ lt) lt
    rw [List.get_eq_getElem, List.get_eq_getElem] at step
    have sent := (List.forall₂_iff_get.mp before.ordinary).2 k (aligned.1 ▸ lt)
      ((List.forall₂_iff_get.mp before.ordinary).1 ▸ aligned.1 ▸ lt)
    exact not_bootstrap_rechecked sent.sameFamily step (before.plain _ (List.getElem_mem _))

#print axioms PublicSourceTxQueue.recheck

end StackGlue.Poll
