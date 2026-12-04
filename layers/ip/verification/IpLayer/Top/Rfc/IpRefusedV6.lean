import IpLayer.Lemmas.V4.EndSlot
import IpLayer.Lemmas.V6.EndSlot
import IpLayer.Step.Send
import IpLayer.Step.V4.Refused
import IpLayer.Step.V6.Icmp

/-! # IP layer top theorem against `rfc/ip` (`Whole.whole`)

This file: `ipWire_eq_wire`, `ipAddrOf_eq`, `ipCastOf_eq`, `ipSpecOf_eq`, `ipSendRefusalOf_eq`, `ipSendOf_eq`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open IpLayerSend IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerTop
open scoped Classical

/-! ## Bridge lemmas between `IpLayer*` and `RfcFormIpReading` -/

theorem ipWire_eq_wire (l : List U8) : RfcFormIpReading.ipWire l = wire l := rfl

theorem ipAddrOf_eq (a : fictionet_core.addresses.Address) :
    RfcFormIpReading.ipAddrOf a = addrOf a := by
  cases a <;> rfl

theorem ipCastOf_eq (c : fictionet_interface_packets.LinkCast) :
    RfcFormIpReading.ipCastOf c = castOf c := by
  cases c <;> rfl

private theorem ipSpecOf_eq (dst : List UInt8) (sp : fictionet_interface_datagrams.Specific) :
    RfcFormIpReading.ipSpecOf dst sp = specOf dst sp := by
  cases sp <;> rfl

theorem ipSendRefusalOf_eq (f : fictionet_interface_datagrams.SendRefusal) :
    RfcFormIpReading.ipSendRefusalOf f = sendRefusalOf f := by
  cases f <;> rfl

theorem ipSendOf_eq (rq : fictionet_interface_datagrams.IpSend U32 Unit) (pay : List UInt8) :
    RfcFormIpReading.ipSendOf rq pay = sendOf rq pay := rfl

theorem readUp4_to_reading
    (u : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)))
    (u' : Whole.Up) (h : ReadUp4 u u') :
    RfcFormIpReading.ipReading.up (.record u) u' := by
  cases u with
  | Upward up =>
    cases up with
    | Transport pr d =>
      cases u' with
      | upward up' =>
        cases up' with
        | transport pr' r =>
          obtain ⟨hpr, hd⟩ := h
          refine ⟨hpr, Or.inl ?_⟩
          simpa only [RfcFormIpReading.ipReadDg4, ReadDatagram4, ipWire_eq_wire, ipSpecOf_eq, ipCastOf_eq] using hd
        | _ => cases h
      | _ => cases h
    | Error pr e =>
      cases u' with
      | upward up' =>
        cases up' with
        | error pr' r =>
          obtain ⟨hpr, he⟩ := h
          refine ⟨hpr, Or.inl ?_⟩
          simpa only [RfcFormIpReading.ipReadErr4, ReadError4, ipWire_eq_wire, ipSpecOf_eq] using he
        | _ => cases h
      | _ => cases h
  | ProbeDue _ _ => cases h

theorem readUp6_to_reading
    (u : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)))
    (u' : Whole.Up) (h : ReadUp6 u u') :
    RfcFormIpReading.ipReading.up (.record u) u' := by
  cases u with
  | Upward up =>
    cases up with
    | Transport pr d =>
      cases u' with
      | upward up' =>
        cases up' with
        | transport pr' r =>
          obtain ⟨hpr, hd⟩ := h
          refine ⟨hpr, Or.inr ?_⟩
          unfold RfcFormIpReading.ipReadDg6
          simp only [ipWire_eq_wire, ipSpecOf_eq]
          rcases hd with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
          refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_, h10, h11, h12⟩
          cases hdl : d.link <;> simp [hdl, bne] at h9 ⊢ <;> exact h9
        | _ => cases h
      | _ => cases h
    | Error pr e =>
      cases u' with
      | upward up' =>
        cases up' with
        | error pr' r =>
          obtain ⟨hpr, he⟩ := h
          refine ⟨hpr, Or.inr ?_⟩
          simpa only [RfcFormIpReading.ipReadErr6, ReadError6, ipWire_eq_wire, ipSpecOf_eq] using he
        | _ => cases h
      | _ => cases h
  | ProbeDue _ _ => cases h

/-! ## Pure `Runs`, `latest`, `Kept`, and `ReasmV6Inv` helpers -/

theorem runs_append_list {Q E : Type} {init : Q → Prop} {step : Q → E → Q → Prop}
    {l es : List E} {q q' : Q}
    (h1 : Machines.Rfc.Runs init step l q) (h2 : Machines.Rfc.Runs (· = q) step es q') :
    Machines.Rfc.Runs init step (l ++ es) q' := by
  induction h2 with
  | nil heq => subst heq; simpa using h1
  | snoc _ hstep ih =>
    rw [← List.append_assoc]
    exact .snoc ih hstep

theorem latest_append {E B U W D : Type} (r : Machines.Rfc E B U W D) (l es : List E) :
    r.latest (l ++ es) = max (r.latest l) (r.latest es) := by
  induction l with
  | nil => simp [Machines.Rfc.latest]
  | cons e l ih =>
    simp only [List.cons_append, Machines.Rfc.latest, ih, Nat.max_assoc]

theorem latest_singleton_none {E B U W D : Type} (r : Machines.Rfc E B U W D) (e : E)
    (h : r.time e = none) : r.latest [e] = 0 := by
  simp [Machines.Rfc.latest, h]

theorem latest_singleton_some {E B U W D : Type} (r : Machines.Rfc E B U W D) (e : E) (t : Nat)
    (h : r.time e = some t) : r.latest [e] = t := by
  simp [Machines.Rfc.latest, h]

private theorem latest_all_none {E B U W D : Type} (r : Machines.Rfc E B U W D) (es : List E)
    (hall : ∀ e ∈ es, r.time e = none) : r.latest es = 0 := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    simp only [Machines.Rfc.latest, hall e List.mem_cons_self, Option.getD_none,
      ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))]
    rfl

theorem latest_all_some {E B U W D : Type} (r : Machines.Rfc E B U W D) (es : List E) (t : Nat)
    (hall : ∀ e ∈ es, r.time e = some t) (hne : es ≠ []) : r.latest es = t := by
  induction es with
  | nil => exact absurd rfl hne
  | cons e rest ih =>
    have he := hall e List.mem_cons_self
    simp only [Machines.Rfc.latest, he, Option.getD_some]
    cases rest with
    | nil => simp [Machines.Rfc.latest]
    | cons e2 rest2 =>
      rw [ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)) (List.cons_ne_nil _ _)]
      exact Nat.max_self t

theorem runs_reasm_first_le_latest (cfg : HostConfig) (ch : Whole.Choices) :
    ∀ {l : List Whole.Ev} {q : Whole.State},
      Machines.Rfc.Runs Whole.State.Initial (Whole.Step cfg ch) l q →
      ∀ kr ∈ q.reasm, kr.2.first ≤ (Whole.whole cfg ch).latest l := by
  intro l q hrun
  induction hrun with
  | nil hinit =>
    intro kr hmem
    rw [hinit.2.2.2.2.2.2.1] at hmem; cases hmem
  | snoc hprev hstep ih =>
    rename_i l0 q0 q1 e
    have hle_prev : (Whole.whole cfg ch).latest l0 ≤ (Whole.whole cfg ch).latest (l0 ++ [e]) := by
      rw [latest_append]; exact Nat.le_max_left _ _
    cases e with
    | frag4 now p link =>
      obtain ⟨_, _, _, _, _, _, r', hr', hq1⟩ := hstep
      intro kr hmem
      have hnow_le : now ≤ (Whole.whole cfg ch).latest (l0 ++ [.frag4 now p link]) := by
        rw [latest_append, latest_singleton_some _ _ now rfl]; exact Nat.le_max_right _ _
      rcases hq1 with ⟨_, hq1⟩ | ⟨_, hq1⟩ <;> (
        rw [hq1] at hmem
        simp only [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hf | rfl
        · exact le_trans (ih kr (List.mem_filter.mp hf).1) hle_prev
        · rcases hr' with ⟨_, rfl⟩ | ⟨r0, hm0, _, rfl⟩
          · exact hnow_le
          · exact le_trans (ih (_, r0) hm0) hle_prev)
    | frag6 now p g pos fld =>
      obtain ⟨_, _, _, _, _, r', hr', hq1⟩ := hstep
      intro kr hmem
      have hnow_le : now ≤ (Whole.whole cfg ch).latest (l0 ++ [.frag6 now p g pos fld]) := by
        rw [latest_append, latest_singleton_some _ _ now rfl]; exact Nat.le_max_right _ _
      rcases hq1 with ⟨_, hq1⟩ | ⟨_, hq1⟩ <;> (
        rw [hq1] at hmem
        simp only [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hf | rfl
        · exact le_trans (ih kr (List.mem_filter.mp hf).1) hle_prev
        · rcases hr' with ⟨_, rfl⟩ | ⟨r0, hm0, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
          · exact hnow_le
          · exact le_trans (ih (_, r0) hm0) hle_prev
          · exact le_trans (ih (_, r0) hm0) hle_prev)
    | completeReasm4 _ _ _ _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq1⟩ := hstep
      intro kr hm; rw [hq1] at hm; exact le_trans (ih kr (List.mem_filter.mp hm).1) hle_prev
    | completeReasmIcmp4 _ _ _ _ _ _ _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq1⟩ := hstep
      intro kr hm; rw [hq1] at hm; exact le_trans (ih kr (List.mem_filter.mp hm).1) hle_prev
    | dropReasm4 _ =>
      obtain ⟨_, _, _, _, hq1⟩ := hstep
      intro kr hm; rw [hq1] at hm; exact le_trans (ih kr (List.mem_filter.mp hm).1) hle_prev
    | expireReasm4 _ _ _ =>
      obtain ⟨_, _, _, _, _, _, hq1⟩ := hstep
      intro kr hm; rw [hq1] at hm; exact le_trans (ih kr (List.mem_filter.mp hm).1) hle_prev
    | completeReasm6 _ _ _ _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq1⟩ := hstep
      intro kr hm; rw [hq1] at hm; exact le_trans (ih kr (List.mem_filter.mp hm).1) hle_prev
    | completeReasmIcmp6 _ _ _ _ _ _ _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq1⟩ := hstep
      intro kr hm; rw [hq1] at hm; exact le_trans (ih kr (List.mem_filter.mp hm).1) hle_prev
    | completeReasmReject6 _ _ _ _ _ _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq1⟩ := hstep
      intro kr hm; rw [hq1] at hm; exact le_trans (ih kr (List.mem_filter.mp hm).1) hle_prev
    | dropReasm6 _ =>
      obtain ⟨_, _, _, _, hq1⟩ := hstep
      intro kr hm; rw [hq1] at hm; exact le_trans (ih kr (List.mem_filter.mp hm).1) hle_prev
    | releaseHeld _ _ _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hq1⟩ := hstep
      intro kr hm; rw [hq1] at hm; exact le_trans (ih kr (List.mem_filter.mp hm).1) hle_prev
    | expireReasm6 _ _ _ =>
      obtain ⟨_, _, _, _, _, _, hq1⟩ := hstep
      intro kr hm; rw [hq1] at hm; exact le_trans (ih kr (List.mem_filter.mp hm).1) hle_prev
    | recv4 _ _ _ =>
      obtain ⟨_, _, _, hq1⟩ := hstep
      intro kr hm; rw [hq1] at hm; exact le_trans (ih kr hm) hle_prev
    | recv6 _ _ _ =>
      obtain ⟨_, hq1⟩ := hstep
      intro kr hm; rw [hq1] at hm; exact le_trans (ih kr hm) hle_prev
    | send4Unsent _ _ _ _ _ _ _ =>
      obtain ⟨_, _, _, _, hq1⟩ := hstep
      intro kr hm; rw [hq1] at hm; exact le_trans (ih kr hm) hle_prev
    | send6Unsent _ _ _ _ _ _ =>
      obtain ⟨_, _, _, _, _, hq1⟩ := hstep
      intro kr hm; rw [hq1] at hm; exact le_trans (ih kr hm) hle_prev
    | maxSizes _ _ _ =>
      obtain ⟨_, hq1⟩ := hstep
      intro kr hm; rw [hq1] at hm; exact le_trans (ih kr hm) hle_prev
    | reject6 _ _ _ _ _ =>
      obtain ⟨_, hq1⟩ := hstep
      intro kr hm; rw [hq1] at hm; exact le_trans (ih kr hm) hle_prev
    | icmp4 _ _ _ _ _ _ =>
      obtain ⟨_, _, _, _, _, _, _, hq1⟩ := hstep
      intro kr hm; rw [hq1] at hm; exact le_trans (ih kr hm) hle_prev
    | icmp6 _ _ _ _ _ _ =>
      obtain ⟨_, _, _, _, _, _, hq1⟩ := hstep
      intro kr hm; rw [hq1] at hm; exact le_trans (ih kr hm) hle_prev
    | handBack4 _ _ _ _ _ =>
      obtain ⟨_, hq1⟩ := hstep
      intro kr hm; rw [hq1] at hm; exact le_trans (ih kr hm) hle_prev
    | handBack6 _ _ _ _ _ =>
      obtain ⟨_, hq1⟩ := hstep
      intro kr hm; rw [hq1] at hm; exact le_trans (ih kr hm) hle_prev
    | send4 _ _ _ _ _ _ =>
      obtain ⟨_, _, _, _, _, _, hq1⟩ := hstep
      intro kr hm; rw [hq1] at hm; exact le_trans (ih kr hm) hle_prev
    | send6 _ _ _ _ =>
      obtain ⟨_, _, _, _, _, _, _, _, hq1⟩ := hstep
      intro kr hm; rw [hq1] at hm; exact le_trans (ih kr hm) hle_prev
    | out _ f =>
      obtain ⟨_, _, _, _, _, _, _, hq1⟩ := hstep
      have hqr : q1.reasm = q0.reasm := by
        split_ifs at hq1 <;> [rw [hq1]; (obtain ⟨_, _, _, hq1'⟩ := hq1; rw [hq1'])]
      intro kr hm; rw [hqr] at hm; exact le_trans (ih kr hm) hle_prev
    | outUnsent _ _ =>
      obtain ⟨_, _, _, hq1⟩ := hstep
      intro kr hm; rw [hq1] at hm; exact le_trans (ih kr hm) hle_prev
    | outTooBig _ _ =>
      obtain ⟨_, _, _, _, hq1⟩ := hstep
      intro kr hm; rw [hq1] at hm; exact le_trans (ih kr hm) hle_prev
    | linkUnreachable _ | setAcquiring4 _ | linkMtu _ =>
      intro kr hm; rw [hstep] at hm; exact le_trans (ih kr hm) hle_prev
    | advice _ _ | linkFailure _ | raise _ _ _ | forget _ _ =>
      obtain ⟨_, _, hq1⟩ := hstep
      intro kr hm; rw [hq1] at hm; exact le_trans (ih kr hm) hle_prev

theorem reasmV6Inv_of_step {cfg : HostConfig} {ch : Whole.Choices}
    {q q' : Whole.State} {ev : Whole.Ev}
    (hstep : Whole.Step cfg ch q ev q')
    (hnot6 : ∀ t p g pos fld, ev ≠ .frag6 t p g pos fld)
    (hinv6 : ReasmV6Inv cfg q.reasm) : ReasmV6Inv cfg q'.reasm :=
  IpLayerV6.reasmV6Entries_of_step hstep hnot6 hinv6

private theorem forall₂_append {α β : Type} {R : α → β → Prop}
    {a1 a2 : List α} {b1 b2 : List β}
    (h1 : List.Forall₂ R a1 b1) (h2 : List.Forall₂ R a2 b2) :
    List.Forall₂ R (a1 ++ a2) (b1 ++ b2) := by
  induction h1 with
  | nil => exact h2
  | cons hab _ ih => exact .cons hab ih

abbrev IpEv :=
  Machines.Calls.Ev
    (fictionet_interface_packets.ToIp (Slice U8))
    (fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)))
    (fictionet_interface_datagrams.IpSend U32 Unit)
    (fictionet_core.layer.PairRefusal
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.PortUnreachable
        (fictionet_interface_datagrams.Datagram (Slice U8))))
    (fictionet_interface_packets.Frame U32)
    fictionet_interface_packets.Taken
    (U32 × U32 × U8)
    (U32 × U32)
    fictionet_interface_datagrams.SendRefusal

theorem kept_step {cfg : HostConfig} {l es : List Whole.Ev} {q' : Whole.State}
    {h xs : List IpEv}
    (hrun' : Machines.Rfc.Runs Whole.State.Initial (Whole.Step cfg ipChoices) (l ++ es) q')
    (k : Machines.Calls.Kept (Whole.whole cfg ipChoices) RfcFormIpReading.ipReading l h)
    (hb : es.flatMap (Whole.whole cfg ipChoices).below =
      Machines.Calls.tookBelow RfcFormIpReading.ipReading h xs)
    (ha : es.flatMap (Whole.whole cfg ipChoices).above =
      Machines.Calls.tookAbove RfcFormIpReading.ipReading h xs)
    (hu : List.Forall₂ RfcFormIpReading.ipReading.up (Machines.Calls.ups xs)
      (es.flatMap (Whole.whole cfg ipChoices).up))
    (hd : List.Forall₂ RfcFormIpReading.ipReading.down (Machines.Calls.downs xs)
      (es.flatMap (Whole.whole cfg ipChoices).down)) :
    Machines.Calls.Kept (Whole.whole cfg ipChoices) RfcFormIpReading.ipReading (l ++ es) (h ++ xs) where
  allowed := ⟨q', hrun'⟩
  below := by
    rw [List.flatMap_append, k.below, Machines.Calls.tookBelow_append, List.nil_append, hb]
  above := by
    rw [List.flatMap_append, k.above, Machines.Calls.tookAbove_append, List.nil_append, ha]
  up := by
    show List.Forall₂ RfcFormIpReading.ipReading.up
      (Machines.Calls.ups (h ++ xs)) ((l ++ es).flatMap (Whole.whole cfg ipChoices).up)
    rw [Machines.Calls.ups_append, List.flatMap_append]
    exact forall₂_append k.up hu
  down := by
    show List.Forall₂ RfcFormIpReading.ipReading.down
      (Machines.Calls.downs (h ++ xs)) ((l ++ es).flatMap (Whole.whole cfg ipChoices).down)
    rw [Machines.Calls.downs_append, List.flatMap_append]
    exact forall₂_append k.down hd

theorem kept_offered {cfg : HostConfig} {l : List Whole.Ev} {h : List IpEv}
    (b : fictionet_interface_packets.ToIp (Slice U8))
    (k : Machines.Calls.Kept (Whole.whole cfg ipChoices) RfcFormIpReading.ipReading l h) :
    Machines.Calls.Kept (Whole.whole cfg ipChoices) RfcFormIpReading.ipReading l (h ++ [.offered b]) where
  allowed := k.allowed
  below := by
    rw [Machines.Calls.tookBelow_append, List.nil_append]
    simp [Machines.Calls.tookBelow, k.below]
  above := by
    rw [Machines.Calls.tookAbove_append, List.nil_append]
    simp [Machines.Calls.tookAbove, k.above]
  up := by
    rw [Machines.Calls.ups_append]
    simpa [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil] using k.up
  down := by
    rw [Machines.Calls.downs_append]
    simpa [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil] using k.down

/-! ## Internal invariant relation `IpRelCore` -/

/-- State invariant between the translated `Ip` layer and `Whole.whole`.
Every quiescent state (between `arrive`/`HeldThen` steps) has `q.held = none`
via `IpInv.heldNone`; when `arrive` answers `Arrival.Held`, the transient
`q.held = some k` state is discharged directly by `HeldThen` (which either
delivers via `.completeReasm*` or releases via `.releaseHeld k` upon an
explicit upper-layer `.released` event), matching `LayerJoin.chain_arrive` /
`LayerJoin.chain_held` and `LayerRfc.Reach.release` / `Reach.heldRefused`. -/
def IpRelEntries {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (zeroOk : FictionetSpec.Ip.Host.Zero → Prop)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (l : List Whole.Ev) (h : List IpEv) : Prop :=
  ∃ q : Whole.State,
    Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) l q ∧
    IpInv mem c e4 e6 g4 g6 s q ∧
    ReasmV6Entries zeroOk q.reasm ∧
    Machines.Calls.Kept (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices) RfcFormIpReading.ipReading l h ∧
    s.host.now.val = (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).latest l

abbrev IpRelCore {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) :=
  IpRelEntries mem c e4 e6 g4 g6 (V6ZeroOk (hostOf c e4 e6 g4 g6))

/-! ## Arrivals that end the reassembly of their key first

`Ip::expire_key` ends an overdue reassembly of the arriving fragment's key before the fragment is taken: the
arrival's events are one silent `expireReasm` (`pre`) and then its own. Everything an arrival proves is proved
from the state the `pre` events leave, and `arrive_goal_of_pre` takes it back to the state before them. -/

/-- What an arrival must provide, from the state after its `pre` events, is enough for the state before them. -/
theorem arrive_goal_of_pre
    {S E B U W D Bl Ab Rq Rd Rf Ur Q A N K : Type}
    (m : fictionet_core.layer.Takes S Bl Ab Rf Ur Rq Rd N K) (r : Machines.Rfc E B U W D)
    (backUp : Ur → Ab → Prop)
    (Rel : S → List E → List (Machines.Calls.Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop)
    (s' : S) (a : fictionet_core.layer.Arrival Ab Rf) (b : Bl) (now : U64) (l pre : List E)
    (h : List (Machines.Calls.Ev Bl Ab Rq Ur Rd Rf Q A N))
    (hclk : r.clock (l ++ pre) now = r.clock l now)
    (hat : r.At (r.clock l now) pre)
    (hont : Machines.Calls.OnTime r l pre (r.clock l now) (r.clock l now))
    (hG : ∃ es, (a ≠ .Held → Rel s' ((l ++ pre) ++ es) (h ++ .below b :: Machines.Calls.answer a)) ∧
        r.At (r.clock (l ++ pre) now) es ∧
        Machines.Calls.OnTime r (l ++ pre) es (r.clock (l ++ pre) now) (r.clock (l ++ pre) now) ∧
        (a = .Held → Machines.Calls.HeldThen m r backUp Rel s' ((l ++ pre) ++ es) (h ++ [.below b]) now) ∧
        ∀ x, a = .Up x → ∀ why, backUp why x → ∃ s'' es', m.refused s' now why = ok s'' ∧
          Rel s'' ((l ++ pre) ++ es ++ es') (h ++ .below b :: Machines.Calls.answer a ++ [.above (.refusal why)]) ∧
          r.At (r.clock ((l ++ pre) ++ es) now) es' ∧
          Machines.Calls.OnTime r ((l ++ pre) ++ es) es' (r.clock ((l ++ pre) ++ es) now)
            (r.clock ((l ++ pre) ++ es) now)) :
    ∃ es, (a ≠ .Held → Rel s' (l ++ es) (h ++ .below b :: Machines.Calls.answer a)) ∧
        r.At (r.clock l now) es ∧ Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now) ∧
        (a = .Held → Machines.Calls.HeldThen m r backUp Rel s' (l ++ es) (h ++ [.below b]) now) ∧
        ∀ x, a = .Up x → ∀ why, backUp why x → ∃ s'' es', m.refused s' now why = ok s'' ∧
          Rel s'' (l ++ es ++ es') (h ++ .below b :: Machines.Calls.answer a ++ [.above (.refusal why)]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          Machines.Calls.OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now) := by
  obtain ⟨es, hrel, hat1, hont1, hheld, href⟩ := hG
  refine ⟨pre ++ es, fun hne => by simpa [List.append_assoc] using hrel hne, ?_, ?_,
    fun hh => by simpa [List.append_assoc] using hheld hh, ?_⟩
  · intro e he t' ht'
    rcases List.mem_append.mp he with h1 | h2
    · exact hat e h1 t' ht'
    · rw [← hclk]; exact hat1 e h2 t' ht'
  · intro hrec
    have h1 := hont hrec
    have h2 := hont1 (by rw [hclk]; exact h1)
    rw [hclk] at h2
    simpa [List.append_assoc] using h2
  · intro x hx why hbu
    obtain ⟨s'', es', hok, hrel2, hat2, hont2⟩ := href x hx why hbu
    refine ⟨s'', es', hok, by simpa [List.append_assoc] using hrel2, ?_, ?_⟩
    · simpa [List.append_assoc] using hat2
    · simpa [List.append_assoc] using hont2

/-- The `pre` events of an arrival leave a related state with the same clock, and are on time. -/
theorem pre_facts {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    {s s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb} {q q0 : Whole.State} {l pre : List Whole.Ev} {h : List IpEv}
    (now : U64) (t : Nat)
    (hrun : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) l q)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hkept : Machines.Calls.Kept (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices) RfcFormIpReading.ipReading l h)
    (hnow : s.host.now.val = (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).latest l)
    (ht : t = max (min now.val (U64.max - 1)) s.host.now.val)
    (hrun_pre : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) (l ++ pre) q0)
    (hinv1 : IpInv mem c e4 e6 g4 g6 s1 q0)
    (hio : ∀ e ∈ pre,
      (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below e = [] ∧
      (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above e = [] ∧
      (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up e = [] ∧
      (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down e = [] ∧
      (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time e = some t)
    (hnow1 : (pre = [] ∧ s1.host.now.val = s.host.now.val) ∨ (pre ≠ [] ∧ s1.host.now.val = t)) :
    Machines.Calls.Kept (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices) RfcFormIpReading.ipReading (l ++ pre) h ∧
    s1.host.now.val = (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).latest (l ++ pre) ∧
    (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).clock (l ++ pre) now =
      (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).clock l now ∧
    (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).At
      ((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).clock l now) pre ∧
    Machines.Calls.OnTime (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices) l pre
      ((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).clock l now)
      ((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).clock l now) := by
  have hclk : (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).clock l now = t := by
    unfold Machines.Rfc.clock Machines.callTime; rw [← hnow]; omega
  have hn1 : s1.host.now.val = (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).latest (l ++ pre) := by
    rcases hnow1 with ⟨hp, hn⟩ | ⟨hp, hn⟩
    · subst hp; rw [hn, hnow]; simp
    · rw [latest_append, latest_all_some (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices) pre t (fun e he => (hio e he).2.2.2.2) hp, ← hnow, hn]; omega
  have hat : (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).At ((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).clock l now) pre := by
    intro e he t' ht'
    rw [(hio e he).2.2.2.2, Option.some.injEq] at ht'; rw [← ht', hclk]
  refine ⟨?_, hn1, ?_, hat, ?_⟩
  · have := kept_step (xs := []) hrun_pre hkept
      (by simp [Machines.Calls.tookBelow, List.flatMap_eq_nil_iff.mpr (fun e he => (hio e he).1)])
      (by simp [Machines.Calls.tookAbove, List.flatMap_eq_nil_iff.mpr (fun e he => (hio e he).2.1)])
      (by simp [Machines.Calls.ups, List.flatMap_eq_nil_iff.mpr (fun e he => (hio e he).2.2.1)])
      (by simp [Machines.Calls.downs, List.flatMap_eq_nil_iff.mpr (fun e he => (hio e he).2.2.2.1)])
    simpa using this
  · unfold Machines.Rfc.clock Machines.callTime; rw [← hn1, ← hnow]
    rcases hnow1 with ⟨_, hn⟩ | ⟨_, hn⟩ <;> (first | (rw [hn]; omega) | rw [hn])
  · exact onTime_of_runs mem c e4 e6 g4 g6 s s1 l pre q q0 hrun hinv hrun_pre hinv1 _ hat

/-- The events an arrival logs when it settles the owed queue first (`IpLayerFrontFitting.SettlePre`):
`outTooBig` at `t`, taking and giving nothing, leaving the clock at `t` when any is made. -/
private theorem pre_of_settle {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128} {t : Nat}
    {s s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb} {q q0 : Whole.State} {l pre : List Whole.Ev}
    (hpre : IpLayerFrontFitting.SettlePre mem c e4 e6 g4 g6 t s s1 q q0 pre)
    (hrun : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) l q) :
    Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) (l ++ pre) q0 ∧
    (∀ e ∈ pre,
      (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below e = [] ∧
      (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above e = [] ∧
      (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up e = [] ∧
      (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down e = [] ∧
      (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time e = some t) ∧
    ((pre = [] ∧ s1.host.now.val = s.host.now.val) ∨ (pre ≠ [] ∧ s1.host.now.val = t)) ∧
    q0.reasm = q.reasm := by
  obtain ⟨ds, rfl, hruns, hq0, _, _, _, hnil, hcons⟩ := hpre
  refine ⟨runs_append_list hrun hruns, fun e he => ?_, ?_, by rw [hq0]⟩
  · obtain ⟨f, _, rfl⟩ := List.mem_map.mp he
    exact IpLayerFrontFitting.outTooBig_io _ _ _ f
  · by_cases hd : ds = []
    · subst hd; exact Or.inl ⟨rfl, by rw [hnil rfl]⟩
    · exact Or.inr ⟨by simpa using hd, hcons hd⟩

/-- The `pre` events of an IPv4 arrival: nothing, one silent `expireReasm4` at `t`, or the owed queue's
settling. -/
theorem pre_of_arrival4 {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128} {t : Nat}
    {s s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb} {q q0 : Whole.State} {l pre : List Whole.Ev}
    (hpre : ArrivalPre mem c e4 e6 g4 g6 t s s1 q q0 pre ∨
      IpLayerFrontFitting.SettlePre mem c e4 e6 g4 g6 t s s1 q q0 pre)
    (hrun : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) l q) :
    Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) (l ++ pre) q0 ∧
    (∀ e ∈ pre,
      (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below e = [] ∧
      (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above e = [] ∧
      (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up e = [] ∧
      (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down e = [] ∧
      (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time e = some t) ∧
    ((pre = [] ∧ s1.host.now.val = s.host.now.val) ∨ (pre ≠ [] ∧ s1.host.now.val = t)) := by
  rcases hpre with hpre | hpre
  · rcases hpre with ⟨rfl, rfl, rfl⟩ | ⟨ev0, rfl, hst, hb, ha, hu, hd, htm, hinv1, hnow1, _, _, _⟩
    · exact ⟨by simpa using hrun, (fun e he => by cases he), Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨Machines.Rfc.Runs.snoc hrun hst, fun e he => by
        simp only [List.mem_singleton] at he; subst he; exact ⟨hb, ha, hu, hd, htm⟩, Or.inr ⟨by simp, hnow1⟩⟩
  · obtain ⟨h1, h2, h3, _⟩ := pre_of_settle hpre hrun
    exact ⟨h1, h2, h3⟩

/-- The reassembly table of the state an IPv4 arrival's `pre` events leave has no IPv6 slot the arrival's
state had not. -/
theorem reasmV6Inv_of_pre4 {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128} {t : Nat}
    {s s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb} {q q0 : Whole.State} {pre : List Whole.Ev}
    (hpre : ArrivalPre mem c e4 e6 g4 g6 t s s1 q q0 pre ∨
      IpLayerFrontFitting.SettlePre mem c e4 e6 g4 g6 t s s1 q q0 pre)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm) :
    ReasmV6Inv (hostOf c e4 e6 g4 g6) q0.reasm := by
  rcases hpre with hpre | hpre
  · rcases hpre with ⟨_, _, rfl⟩ | ⟨ev0, _, hst0, hb0, _, _, _, _, _, _, _, _, _⟩
    · exact hinv6
    · have hn6 : ∀ t p0 g0 pos0 fld0, ev0 ≠ .frag6 t p0 g0 pos0 fld0 := by
        intro t p0 g0 pos0 fld0 heq; rw [heq] at hb0; cases hb0
      exact reasmV6Inv_of_step hst0 hn6 hinv6
  · obtain ⟨ds, _, _, hq0, _⟩ := hpre
    have : q0.reasm = q.reasm := by rw [hq0]
    rw [this]; exact hinv6

/-- The `pre` events of an IPv6 arrival: nothing, one silent `expireReasm6` at `t`, or the owed queue's
settling. -/
theorem pre_of_arrival6 {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128} {t : Nat} {eff : U64}
    {s s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb} {q q0 : Whole.State} {l pre : List Whole.Ev}
    (hpre : ArrivalPre6 mem c e4 e6 g4 g6 eff s s1 q q0 pre ∨
      IpLayerFrontFitting.SettlePre mem c e4 e6 g4 g6 t s s1 q q0 pre) (heff : eff.val = t)
    (hrun : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) l q) :
    Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) (l ++ pre) q0 ∧
    (∀ e ∈ pre,
      (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below e = [] ∧
      (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above e = [] ∧
      (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up e = [] ∧
      (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down e = [] ∧
      (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time e = some t) ∧
    ((pre = [] ∧ s1.host.now.val = s.host.now.val) ∨ (pre ≠ [] ∧ s1.host.now.val = t)) := by
  rcases hpre with hpre | hpre
  · rcases hpre with ⟨rfl, rfl, rfl⟩ | ⟨ev0, rfl, hst, hb, ha, hu, hd, htm, hinv1, hinv61, hnow1, _, _⟩
    · exact ⟨by simpa using hrun, (fun e he => by cases he), Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨Machines.Rfc.Runs.snoc hrun hst, fun e he => by
        simp only [List.mem_singleton] at he; subst he; exact ⟨hb, ha, hu, hd, by rw [htm, heff]⟩,
        Or.inr ⟨by simp, by rw [hnow1, heff]⟩⟩
  · obtain ⟨h1, h2, h3, _⟩ := pre_of_settle hpre hrun
    exact ⟨h1, h2, h3⟩

/-! ## `Ip.refused` helpers (for IPv4 and IPv6 upward records) -/

private theorem ip_refused_version (pkt : Slice U8) (hne : 0 < pkt.length) :
    ∃ (b0 ver : U8),
      core.slice.Slice.is_empty pkt = ok false ∧
      Slice.index_usize pkt 0#usize = ok b0 ∧
      (b0 >>> 4#i32) = ok ver ∧
      ver.val = byteAt (wire pkt.val) 0 / 16 := by
  have hempty : core.slice.Slice.is_empty pkt = ok false := by
    unfold core.slice.Slice.is_empty
    have h0 : pkt.length ≠ 0 := by omega
    simp [Slice.len, h0]
  obtain ⟨b0, hb0_ok, hb0_eq⟩ := slice_idx_ok pkt 0#usize 0 rfl hne
  obtain ⟨ver, hver_ok, hver_val, _⟩ := ok_of_spec
    (U8.ShiftRight_IScalar_spec (x := b0) (y := 4#i32) (by decide) (by decide))
  refine ⟨b0, ver, hempty, hb0_ok, hver_ok, ?_⟩
  rw [hver_val, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ (4#i32).toNat = 16 by decide]
  have hba0 : byteAt (wire pkt.val) 0 = b0.val := by
    have hlt0 : 0 < pkt.val.length := by simpa [Slice.length] using hne
    unfold byteAt wire
    rw [List.getElem?_map, List.getElem?_eq_getElem hlt0]
    simp only [Option.map_some, Option.getD_some, hb0_eq, UInt8.toNat_ofBitVec, UScalar.bv_toNat]
  rw [hba0]

private theorem ip_refused_step {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (now eff : U64)
    (h_tick h' : Host M A4 A6 R4 R6 Sl Re Ms Mb)
    (why : fictionet_core.layer.PairRefusal
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.PortUnreachable
        (fictionet_interface_datagrams.Datagram (Slice U8))))
    (d : fictionet_interface_datagrams.Datagram (Slice U8)) (which : Refused) (b0 ver : U8)
    (href : refusal_of why = ok (some (d, which)))
    (htick : Host.tick mem s.host now = ok (eff, h_tick))
    (hempty : core.slice.Slice.is_empty d.packet = ok false)
    (hb0 : Slice.index_usize d.packet 0#usize = ok b0)
    (hver : (b0 >>> 4#i32) = ok ver)
    (hcall : (if ver = 6#u8 then v6.refused mem h_tick eff d.link d.packet which
              else v4.refused mem h_tick eff d.link d.packet which) = ok h') :
    Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
      mem s now why = ok { s with host := h' } := by
  have hspec : Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
      mem s now why ⦃ res => res = { s with host := h' } ⦄ := by
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
    have hr : refusal_of why ⦃ o => o = some (d, which) ⦄ := by rw [href]; simp
    have ht : Host.tick mem s.host now ⦃ p => p = (eff, h_tick) ⦄ := by rw [htick]; simp
    have he : core.slice.Slice.is_empty d.packet ⦃ b => b = false ⦄ := by rw [hempty]; simp
    have hb : Slice.index_usize d.packet 0#usize ⦃ x => x = b0 ⦄ := by rw [hb0]; simp
    have hv : (b0 >>> 4#i32) ⦃ v => v = ver ⦄ := by rw [hver]; simp
    step with hr as ⟨o, ho⟩; subst ho
    step with ht as ⟨now1, h1, h1e, h2e⟩; subst h1e; subst h2e
    step with he as ⟨b, hb_eq⟩; subst hb_eq
    simp only [Bool.false_eq_true, ↓reduceIte]
    step with hb as ⟨i, hi_eq⟩; subst hi_eq
    step with hv as ⟨v, hv_eq⟩; subst hv_eq
    split_ifs at hcall ⊢
    · have hc : v6.refused mem h1 now1 d.link d.packet which ⦃ x => x = h' ⦄ := by rw [hcall]; simp
      step with hc as ⟨x, hx⟩; subst hx; simp
    · have hc : v4.refused mem h1 now1 d.link d.packet which ⦃ x => x = h' ⦄ := by rw [hcall]; simp
      step with hc as ⟨x, hx⟩; subst hx; simp
  obtain ⟨res, hres, rfl⟩ := ok_of_spec hspec
  exact hres

theorem ip_refused_v4 {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb} {l : List Whole.Ev} {h : List IpEv}
    (now : U64)
    (u : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)))
    (hrel : IpRelCore mem c e4 e6 g4 g6 s l h)
    (htr : ∀ pr d, u = .Upward (.Transport pr d) → 0 < d.packet.length ∧ byteAt (wire d.packet.val) 0 / 16 = 4)
    (herr_now : ∀ pr e, u = .Upward (.Error pr e) → min now.val (U64.max - 1) ≤ s.host.now.val)
    (hupward : ∃ up, u = .Upward up)
    (why : fictionet_core.layer.PairRefusal
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.PortUnreachable
        (fictionet_interface_datagrams.Datagram (Slice U8))))
    (hbu : RfcFormIpReading.ipBackUp why u) :
    ∃ s'' es',
      Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
        mem s now why = ok s'' ∧
      IpRelCore mem c e4 e6 g4 g6 s'' (l ++ es') (h ++ [.above (.refusal why)]) ∧
      (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).At
        ((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).clock l now) es' ∧
      Machines.Calls.OnTime (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices) l es'
        ((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).clock l now)
        ((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).clock l now) := by
  obtain ⟨q, hrun, hinv, hinv6, hkept, hnow_eq⟩ := hrel
  set r := Whole.whole (hostOf c e4 e6 g4 g6) ipChoices
  have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
    simp only [Machines.Rfc.clock, Machines.callTime, r, hnow_eq]
  rcases hbu with rfl | ⟨pr, d, rfl, rfl⟩
  · rcases hupward with ⟨up, rfl⟩
    cases up with
    | Error pr e =>
        have hle := herr_now pr e rfl
        have hclk_eq : r.clock l now = s.host.now.val := by rw [hclk]; omega
        let ev' : Whole.Ev := .handBack4 (r.clock l now) [] .unicast .noTransport []
        have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q ev' q :=
          ⟨Or.inl rfl, by cases q; simp⟩
        have hrun' := Machines.Rfc.Runs.snoc hrun hstep
        have hkept' := kept_step (xs := [.above (.refusal (.Neither (.Upward (.Error pr e))))]) hrun' hkept
          (by simp [Machines.Calls.tookBelow, ev', Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, ev', Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, ev', Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, ev', Whole.whole, Machines.Rfc.ofSteps])
        have hat_ev : r.At (r.clock l now) [ev'] := by
          intro x hx t' ht'
          simp only [List.mem_singleton] at hx; subst hx
          simp only [r, ev', Whole.whole, Machines.Rfc.ofSteps, Option.some.injEq] at ht'; exact ht'.symm
        refine ⟨s, [ev'],
          by unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused; simp only [refusal_of, bind_ok],
          ⟨q, hrun', hinv, hinv6, hkept', ?_⟩, hat_ev,
          onTime_of_runs mem c e4 e6 g4 g6 s s l _ q q hrun hinv hrun' hinv _ hat_ev⟩
        · rw [latest_append, latest_singleton_some _ _ (r.clock l now) rfl, ← hnow_eq, hclk_eq, Nat.max_self]
    | Transport pr d =>
        obtain ⟨hpos, hv4⟩ := htr pr d rfl
        obtain ⟨eff, h_tick, htick_ok, heff_v, htick_eq⟩ := host_tick_val mem s.host now
        subst htick_eq
        have heff_ge : s.host.now.val ≤ eff.val := by omega
        have hinv_t := ipInv_with_now hinv eff heff_ge (by have := hinv.limitNow.2; omega)
        obtain ⟨b0, ver, hempty, hb0_ok, hver_ok, hver_val⟩ := ip_refused_version d.packet hpos
        have hver_ne6 : ver ≠ 6#u8 := by
          have h6v : (6#u8).val = 6 := rfl
          intro h6; rw [h6, h6v] at hver_val; omega
        obtain ⟨h', owe, hrf_ok, hstep, hinv', _, hnow'⟩ :=
          v4_refused_spec mem c e4 e6 g4 g6 { s with host := { s.host with now := eff } } q hinv_t
            eff (r.clock l now) d.link d.packet .Protocol
        have hrf_full :
            Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
              mem s now (.Neither (.Upward (.Transport pr d))) = ok { s with host := h' } :=
          ip_refused_step mem s now eff _ h' _ d .Protocol b0 ver rfl htick_ok hempty hb0_ok hver_ok
            (by simp only [hver_ne6, ↓reduceIte, hrf_ok])
        let ev' : Whole.Ev := .handBack4 (r.clock l now) (wire d.packet.val) (castOf d.link) .noTransport owe
        let q' : Whole.State := { q with owed := q.owed ++ owe }
        have hrun' := Machines.Rfc.Runs.snoc hrun hstep
        have hkept' := kept_step (xs := [.above (.refusal (.Neither (.Upward (.Transport pr d))))]) hrun' hkept
          (by simp [Machines.Calls.tookBelow, ev', Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, ev', Whole.whole, Machines.Rfc.ofSteps, ipWire_eq_wire, ipCastOf_eq])
          (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, ev', Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, ev', Whole.whole, Machines.Rfc.ofSteps])
        have hat_ev : r.At (r.clock l now) [ev'] := by
          intro x hx t' ht'
          simp only [List.mem_singleton] at hx; subst hx
          simp only [r, ev', Whole.whole, Machines.Rfc.ofSteps, Option.some.injEq] at ht'; exact ht'.symm
        refine ⟨{ s with host := h' }, [ev'], hrf_full, ⟨q', hrun', hinv', hinv6, hkept', ?_⟩, hat_ev,
          onTime_of_runs mem c e4 e6 g4 g6 s { s with host := h' } l _ q q' hrun hinv hrun' hinv' _ hat_ev⟩
        · show h'.now.val = r.latest (l ++ [ev'])
          rw [hnow', latest_append, latest_singleton_some _ _ (r.clock l now) rfl, ← hnow_eq, hclk]
          change eff.val = max s.host.now.val (max (min now.val (U64.max - 1)) s.host.now.val); omega
  · obtain ⟨hpos, hv4⟩ := htr pr d rfl
    obtain ⟨eff, h_tick, htick_ok, heff_v, htick_eq⟩ := host_tick_val mem s.host now
    subst htick_eq
    have heff_ge : s.host.now.val ≤ eff.val := by omega
    have hinv_t := ipInv_with_now hinv eff heff_ge (by have := hinv.limitNow.2; omega)
    obtain ⟨b0, ver, hempty, hb0_ok, hver_ok, hver_val⟩ := ip_refused_version d.packet hpos
    have hver_ne6 : ver ≠ 6#u8 := by
      have h6v : (6#u8).val = 6 := rfl
      intro h6; rw [h6, h6v] at hver_val; omega
    obtain ⟨h', owe, hrf_ok, hstep, hinv', _, hnow'⟩ :=
      v4_refused_spec mem c e4 e6 g4 g6 { s with host := { s.host with now := eff } } q hinv_t
        eff (r.clock l now) d.link d.packet .Port
    have hrf_full :
        Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
          mem s now (.Refused ⟨d⟩) = ok { s with host := h' } :=
      ip_refused_step mem s now eff _ h' _ d .Port b0 ver rfl htick_ok hempty hb0_ok hver_ok
        (by simp only [hver_ne6, ↓reduceIte, hrf_ok])
    let ev' : Whole.Ev := .handBack4 (r.clock l now) (wire d.packet.val) (castOf d.link) .noPort owe
    let q' : Whole.State := { q with owed := q.owed ++ owe }
    have hrun' := Machines.Rfc.Runs.snoc hrun hstep
    have hkept' := kept_step (xs := [.above (.refusal (.Refused ⟨d⟩))]) hrun' hkept
      (by simp [Machines.Calls.tookBelow, ev', Whole.whole, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, ev', Whole.whole, Machines.Rfc.ofSteps, ipWire_eq_wire, ipCastOf_eq])
      (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, ev', Whole.whole, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, ev', Whole.whole, Machines.Rfc.ofSteps])
    have hat_ev : r.At (r.clock l now) [ev'] := by
      intro x hx t' ht'
      simp only [List.mem_singleton] at hx; subst hx
      simp only [r, ev', Whole.whole, Machines.Rfc.ofSteps, Option.some.injEq] at ht'; exact ht'.symm
    refine ⟨{ s with host := h' }, [ev'], hrf_full, ⟨q', hrun', hinv', hinv6, hkept', ?_⟩, hat_ev,
      onTime_of_runs mem c e4 e6 g4 g6 s { s with host := h' } l _ q q' hrun hinv hrun' hinv' _ hat_ev⟩
    · show h'.now.val = r.latest (l ++ [ev'])
      rw [hnow', latest_append, latest_singleton_some _ _ (r.clock l now) rfl, ← hnow_eq, hclk]
      change eff.val = max s.host.now.val (max (min now.val (U64.max - 1)) s.host.now.val); omega

theorem ip_refused_v6 {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb} {l : List Whole.Ev} {h : List IpEv}
    (now : U64)
    (u : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)))
    (hrel : IpRelCore mem c e4 e6 g4 g6 s l h)
    (htr : ∀ pr d, u = .Upward (.Transport pr d) →
      40 ≤ d.packet.length ∧ byteAt (wire d.packet.val) 0 / 16 = 6 ∧
      (∃ pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire d.packet.val) pr.val pos) ∧
      limit6 (wire d.packet.val) ≤ U32.max)
    (herr_now : ∀ pr e, u = .Upward (.Error pr e) → min now.val (U64.max - 1) ≤ s.host.now.val)
    (hupward : ∃ up, u = .Upward up)
    (why : fictionet_core.layer.PairRefusal
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.PortUnreachable
        (fictionet_interface_datagrams.Datagram (Slice U8))))
    (hbu : RfcFormIpReading.ipBackUp why u) :
    ∃ s'' es',
      Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
        mem s now why = ok s'' ∧
      IpRelCore mem c e4 e6 g4 g6 s'' (l ++ es') (h ++ [.above (.refusal why)]) ∧
      (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).At
        ((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).clock l now) es' ∧
      Machines.Calls.OnTime (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices) l es'
        ((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).clock l now)
        ((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).clock l now) := by
  obtain ⟨q, hrun, hinv, hinv6, hkept, hnow_eq⟩ := hrel
  set r := Whole.whole (hostOf c e4 e6 g4 g6) ipChoices
  have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
    simp only [Machines.Rfc.clock, Machines.callTime, r, hnow_eq]
  rcases hbu with rfl | ⟨pr, d, rfl, rfl⟩
  · rcases hupward with ⟨up, rfl⟩
    cases up with
    | Error pr e =>
        have hle := herr_now pr e rfl
        have hclk_eq : r.clock l now = s.host.now.val := by rw [hclk]; omega
        let ev' : Whole.Ev := .handBack4 (r.clock l now) [] .unicast .noTransport []
        have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q ev' q :=
          ⟨Or.inl rfl, by cases q; simp⟩
        have hrun' := Machines.Rfc.Runs.snoc hrun hstep
        have hkept' := kept_step (xs := [.above (.refusal (.Neither (.Upward (.Error pr e))))]) hrun' hkept
          (by simp [Machines.Calls.tookBelow, ev', Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, ev', Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, ev', Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, ev', Whole.whole, Machines.Rfc.ofSteps])
        have hat_ev : r.At (r.clock l now) [ev'] := by
          intro x hx t' ht'
          simp only [List.mem_singleton] at hx; subst hx
          simp only [r, ev', Whole.whole, Machines.Rfc.ofSteps, Option.some.injEq] at ht'; exact ht'.symm
        refine ⟨s, [ev'],
          by unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused; simp only [refusal_of, bind_ok],
          ⟨q, hrun', hinv, hinv6, hkept', ?_⟩, hat_ev,
          onTime_of_runs mem c e4 e6 g4 g6 s s l _ q q hrun hinv hrun' hinv _ hat_ev⟩
        · rw [latest_append, latest_singleton_some _ _ (r.clock l now) rfl, ← hnow_eq, hclk_eq, Nat.max_self]
    | Transport pr d =>
        obtain ⟨h40, hv6, hacc, hlim32⟩ := htr pr d rfl
        obtain ⟨eff, h_tick, htick_ok, heff_v, htick_eq⟩ := host_tick_val mem s.host now
        subst htick_eq
        have heff_ge : s.host.now.val ≤ eff.val := by omega
        have hinv_t := ipInv_with_now hinv eff heff_ge (by have := hinv.limitNow.2; omega)
        obtain ⟨b0, ver, hempty, hb0_ok, hver_ok, hver_val⟩ := ip_refused_version d.packet (by omega)
        have hver_eq6 : ver = 6#u8 := UScalar.eq_of_val_eq (by rw [hver_val, hv6]; rfl)
        obtain ⟨h', owe, q', hrf_ok, hstep, hinv', hcore', _⟩ :=
          v6_refused_spec mem c e4 e6 g4 g6 { s with host := { s.host with now := eff } } q eff
            d.link d.packet .Protocol hinv_t rfl ⟨pr.val, hacc⟩ hlim32
        have hrf_full :
            Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
              mem s now (.Neither (.Upward (.Transport pr d))) = ok { s with host := h' } :=
          ip_refused_step mem s now eff _ h' _ d .Protocol b0 ver rfl htick_ok hempty hb0_ok hver_ok
            (by simp only [hver_eq6, ↓reduceIte, hrf_ok])
        let ev' : Whole.Ev := .handBack6 eff.val (wire d.packet.val) (castOf d.link) .noTransport owe
        have hrun' := Machines.Rfc.Runs.snoc hrun hstep
        have hinv6' := reasmV6Inv_of_step hstep (fun _ _ _ _ _ h => by cases h) hinv6
        have hkept' := kept_step (xs := [.above (.refusal (.Neither (.Upward (.Transport pr d))))]) hrun' hkept
          (by simp [Machines.Calls.tookBelow, ev', Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, ev', Whole.whole, Machines.Rfc.ofSteps, ipWire_eq_wire, ipCastOf_eq])
          (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, ev', Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, ev', Whole.whole, Machines.Rfc.ofSteps])
        have hnow' : h'.now.val = eff.val := by
          have := hcore'.now_eq; rw [this]
        have heff_clk : eff.val = r.clock l now := by rw [hclk, heff_v]; omega
        have hat_ev : r.At (r.clock l now) [ev'] := by
          intro x hx t' ht'
          simp only [List.mem_singleton] at hx; subst hx
          simp only [r, ev', Whole.whole, Machines.Rfc.ofSteps, Option.some.injEq] at ht'; omega
        refine ⟨{ s with host := h' }, [ev'], hrf_full, ⟨q', hrun', hinv', hinv6', hkept', ?_⟩, hat_ev,
          onTime_of_runs mem c e4 e6 g4 g6 s { s with host := h' } l _ q q' hrun hinv hrun' hinv' _ hat_ev⟩
        · show h'.now.val = r.latest (l ++ [ev'])
          rw [hnow', latest_append, latest_singleton_some _ _ eff.val rfl, ← hnow_eq]
          omega
  · obtain ⟨h40, hv6, hacc, hlim32⟩ := htr pr d rfl
    obtain ⟨eff, h_tick, htick_ok, heff_v, htick_eq⟩ := host_tick_val mem s.host now
    subst htick_eq
    have heff_ge : s.host.now.val ≤ eff.val := by omega
    have hinv_t := ipInv_with_now hinv eff heff_ge (by have := hinv.limitNow.2; omega)
    obtain ⟨b0, ver, hempty, hb0_ok, hver_ok, hver_val⟩ := ip_refused_version d.packet (by omega)
    have hver_eq6 : ver = 6#u8 := UScalar.eq_of_val_eq (by rw [hver_val, hv6]; rfl)
    obtain ⟨h', owe, q', hrf_ok, hstep, hinv', hcore', _⟩ :=
      v6_refused_spec mem c e4 e6 g4 g6 { s with host := { s.host with now := eff } } q eff
        d.link d.packet .Port hinv_t rfl ⟨pr.val, hacc⟩ hlim32
    have hrf_full :
        Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
          mem s now (.Refused ⟨d⟩) = ok { s with host := h' } :=
      ip_refused_step mem s now eff _ h' _ d .Port b0 ver rfl htick_ok hempty hb0_ok hver_ok
        (by simp only [hver_eq6, ↓reduceIte, hrf_ok])
    let ev' : Whole.Ev := .handBack6 eff.val (wire d.packet.val) (castOf d.link) .noPort owe
    have hrun' := Machines.Rfc.Runs.snoc hrun hstep
    have hinv6' := reasmV6Inv_of_step hstep (fun _ _ _ _ _ h => by cases h) hinv6
    have hkept' := kept_step (xs := [.above (.refusal (.Refused ⟨d⟩))]) hrun' hkept
      (by simp [Machines.Calls.tookBelow, ev', Whole.whole, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, ev', Whole.whole, Machines.Rfc.ofSteps, ipWire_eq_wire, ipCastOf_eq])
      (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, ev', Whole.whole, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, ev', Whole.whole, Machines.Rfc.ofSteps])
    have hnow' : h'.now.val = eff.val := by
      have := hcore'.now_eq; rw [this]
    have heff_clk : eff.val = r.clock l now := by rw [hclk, heff_v]; omega
    have hat_ev : r.At (r.clock l now) [ev'] := by
      intro x hx t' ht'
      simp only [List.mem_singleton] at hx; subst hx
      simp only [r, ev', Whole.whole, Machines.Rfc.ofSteps, Option.some.injEq] at ht'; omega
    refine ⟨{ s with host := h' }, [ev'], hrf_full, ⟨q', hrun', hinv', hinv6', hkept', ?_⟩, hat_ev,
      onTime_of_runs mem c e4 e6 g4 g6 s { s with host := h' } l _ q q' hrun hinv hrun' hinv' _ hat_ev⟩
    · show h'.now.val = r.latest (l ++ [ev'])
      rw [hnow', latest_append, latest_singleton_some _ _ eff.val rfl, ← hnow_eq]
      omega

end IpLayerTop
