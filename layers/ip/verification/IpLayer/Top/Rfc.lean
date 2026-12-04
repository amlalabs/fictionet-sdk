import IpLayer.Step.Build
import IpLayer.Step.DropTo
import IpLayer.Top.Pads

/-! # IP layer top theorem against `rfc/ip` (`Whole.whole`)

Assembles `IpLayerBuild`, `IpLayerExpire`, `IpLayerSend`, `IpLayerV4`,
`IpLayerV6`, and `IpLayerPads` into the top refinement theorem
`IpLayerTop.ip_meets_rfc` for the translated IP layer (`fictionet_layer_ip.Ip`)
against `FictionetSpec.Ip.Host.Whole.whole` (`core/verification/rfc-form`) in
the Form 2 call form (`Machines.Calls.MeetsRfc`).

* Passes `#stack_shape` Checks B1–B3 & C1–C4 (universal configuration accepted
  by `Ip.build`, 8 `Machines.Storage.SliceLawful` storage hypotheses, `Api`
  admitting every `Ip.max_sizes4` call, shared `RfcFormIpReading.ipReading`,
  zero fixed configuration literals).
* Passes `#rfc_acceptance` Check 2 (zero hand-written constants from
  `layers/ip/verification/` in the statement). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open IpLayerSend IpLayerV4 IpLayerV6 IpLayerExpire IpLayerBuild
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerTop

open scoped Classical

/-! ## Bridge lemmas between `IpLayer*` and `RfcFormIpReading` -/

private theorem ipWire_eq_wire (l : List U8) : RfcFormIpReading.ipWire l = wire l := rfl

private theorem ipAddrOf_eq (a : fictionet_core.addresses.Address) :
    RfcFormIpReading.ipAddrOf a = addrOf a := by
  cases a <;> rfl

private theorem ipCastOf_eq (c : fictionet_interface_packets.LinkCast) :
    RfcFormIpReading.ipCastOf c = castOf c := by
  cases c <;> rfl

private theorem ipSpecOf_eq (dst : List UInt8) (sp : fictionet_interface_datagrams.Specific) :
    RfcFormIpReading.ipSpecOf dst sp = specOf dst sp := by
  cases sp <;> rfl

private theorem ipSendRefusalOf_eq (f : fictionet_interface_datagrams.SendRefusal) :
    RfcFormIpReading.ipSendRefusalOf f = sendRefusalOf f := by
  cases f <;> rfl

private theorem ipSendOf_eq (rq : fictionet_interface_datagrams.IpSend U32 Unit) (pay : List UInt8) :
    RfcFormIpReading.ipSendOf rq pay = sendOf rq pay := rfl

private theorem readUp4_to_reading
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

private theorem readUp6_to_reading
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

private theorem runs_append_list {Q E : Type} {init : Q → Prop} {step : Q → E → Q → Prop}
    {l es : List E} {q q' : Q}
    (h1 : Machines.Rfc.Runs init step l q) (h2 : Machines.Rfc.Runs (· = q) step es q') :
    Machines.Rfc.Runs init step (l ++ es) q' := by
  induction h2 with
  | nil heq => subst heq; simpa using h1
  | snoc _ hstep ih =>
    rw [← List.append_assoc]
    exact .snoc ih hstep

private theorem latest_append {E B U W D : Type} (r : Machines.Rfc E B U W D) (l es : List E) :
    r.latest (l ++ es) = max (r.latest l) (r.latest es) := by
  induction l with
  | nil => simp [Machines.Rfc.latest]
  | cons e l ih =>
    simp only [List.cons_append, Machines.Rfc.latest, ih, Nat.max_assoc]

private theorem latest_singleton_none {E B U W D : Type} (r : Machines.Rfc E B U W D) (e : E)
    (h : r.time e = none) : r.latest [e] = 0 := by
  simp [Machines.Rfc.latest, h]

private theorem latest_singleton_some {E B U W D : Type} (r : Machines.Rfc E B U W D) (e : E) (t : Nat)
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

private theorem latest_all_some {E B U W D : Type} (r : Machines.Rfc E B U W D) (es : List E) (t : Nat)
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

private theorem runs_reasm_first_le_latest (cfg : HostConfig) (ch : Whole.Choices) :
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

private theorem reasmV6Inv_of_step {cfg : HostConfig} {ch : Whole.Choices}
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

private abbrev IpEv :=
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

private theorem kept_step {cfg : HostConfig} {l es : List Whole.Ev} {q' : Whole.State}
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

private theorem kept_offered {cfg : HostConfig} {l : List Whole.Ev} {h : List IpEv}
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

private abbrev IpRelCore {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) :=
  IpRelEntries mem c e4 e6 g4 g6 (V6ZeroOk (hostOf c e4 e6 g4 g6))

/-! ## Arrivals that end the reassembly of their key first

`Ip::expire_key` ends an overdue reassembly of the arriving fragment's key before the fragment is taken: the
arrival's events are one silent `expireReasm` (`pre`) and then its own. Everything an arrival proves is proved
from the state the `pre` events leave, and `arrive_goal_of_pre` takes it back to the state before them. -/

/-- What an arrival must provide, from the state after its `pre` events, is enough for the state before them. -/
private theorem arrive_goal_of_pre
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
private theorem pre_facts {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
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
private theorem pre_of_arrival4 {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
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
private theorem reasmV6Inv_of_pre4 {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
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
private theorem pre_of_arrival6 {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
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

private theorem ip_refused_v4 {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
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

private theorem ip_refused_v6 {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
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

/-! ## `HeldThen` helpers for `V4HeldData` and `V6HeldData` -/

private theorem heldThen_v4 {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb} {q : Whole.State} {l : List Whole.Ev} {h : List IpEv}
    (now : U64)
    (hrun : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) l q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (hkept : Machines.Calls.Kept (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices) RfcFormIpReading.ipReading l h)
    (hnow_eq : s.host.now.val = (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).latest l)
    (hnow_ge : min now.val (U64.max - 1) ≤ s.host.now.val)
    (hd : V4HeldData mem c e4 e6 g4 g6 s q) :
    Machines.Calls.HeldThen
      (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem)
      (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices) RfcFormIpReading.ipBackUp
      (IpRelCore mem c e4 e6 g4 g6) s l h now := by
  set r := Whole.whole (hostOf c e4 e6 g4 g6) ipChoices
  have hclk_eq : r.clock l now = s.host.now.val := by
    simp only [Machines.Rfc.clock, Machines.callTime, r, ← hnow_eq]; omega
  obtain ⟨r', hrel_ok, hrinv', hcnt_r', hdm_r', hhold_r'⟩ :=
    reasm_release_spec mem (hostOf c e4 e6 g4 g6) s.reasm
      (q.reasm.filter (fun e => decide (e.1 ≠ hd.k))) hd.idx hd.k hd.heldInv
  obtain ⟨slots, releasedCache, cacheRead, cacheFloor, noChange⟩ := hd.released_cache
  let q_filt := hd.releasedState
  have hinv_r' : IpInv mem c e4 e6 g4 g6 { host := { s.host with pmtu4 := slots }, reasm := r' } q_filt :=
    { memLaws := hd.hostInv.memLaws, cfgEq := hd.hostInv.cfgEq, cfgOk := hd.hostInv.cfgOk,
      pmax := hd.hostInv.pmax, addr4 := hd.hostInv.addr4, addr6 := hd.hostInv.addr6,
      groups4 := hd.hostInv.groups4, groups6 := hd.hostInv.groups6,
      last4 := hd.hostInv.last4, last4Redir := hd.hostInv.last4Redir, last6 := hd.hostInv.last6,
      reasm := hrinv', reasmV4Ok := hd.hostInv.reasmV4Ok, owed := hd.hostInv.owed,
      icmpCountHalf := hd.hostInv.icmpCountHalf, icmpSize := hd.hostInv.icmpSize,
      owedOk := hd.hostInv.owedOk, limit := hd.hostInv.limit, limit4 := hd.hostInv.limit4,
      limitNow := hd.hostInv.limitNow, paths := hd.hostInv.paths,
      sent4Atomic := hd.hostInv.sent4Atomic, heldNone := rfl, holdNone := hhold_r',
      defaults := hd.hostInv.defaults,
      frozen := ⟨hd.hostInv.frozen.1.trans (by rw [hcnt_r']), hd.hostInv.frozen.2.1,
        by show _ ≤ r'.data_max.val + 20; rw [hdm_r']; exact hd.hostInv.frozen.2.2⟩,
      sound := hd.hostInv.sound, v4Live := hd.hostInv.v4Live, pmtu := hd.hostInv.pmtu,
      pmtu4 := ⟨cacheRead.symm, cacheFloor⟩, acquiring4 := hd.hostInv.acquiring4 }
  have hinv6_filt : ReasmV6Inv (hostOf c e4 e6 g4 g6) q_filt.reasm := reasmV6Inv_filter hinv6 _
  have hlt_hold : s.reasm.holding < s.reasm.count := by rw [hd.holdingEq]; exact hd.idxLt
  obtain ⟨ss, bs, hss, _, _, _, _, _, _⟩ := hd.heldInv.wf.memSlices
  obtain ⟨hvl, hv4_sl, hcast_sl⟩ := hd.slotV4 ss hss
  have hidx_ok : Slice.index_usize ss hd.idx = ok (ss.val[hd.idx.val]'hvl) := by
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec ss hd.idx (by simpa [Slice.length] using hvl))
    rw [hx, hxv]
  have hslot_ok : reasm.Reassembly.slot mem s.reasm hd.idx = ok (ss.val[hd.idx.val]'hvl) := by
    unfold reasm.Reassembly.slot; rw [hss, bind_ok, hidx_ok]
  have hrel_none : Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now none =
      ok { host := { s.host with pmtu4 := slots }, reasm := r' } := by
    unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
    have hlt_idx : hd.idx < s.reasm.count := hd.idxLt
    simp only [hd.holdingEq, hlt_idx, ↓reduceIte, bind_ok, hslot_ok, hd.unitOk, hv4_sl, hcast_sl, releasedCache, hrel_ok]
  have hrel_some_none : Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now (some none) =
      ok { host := { s.host with pmtu4 := slots }, reasm := r' } := by
    unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
    have hlt_idx : hd.idx < s.reasm.count := hd.idxLt
    simp only [hd.holdingEq, hlt_idx, ↓reduceIte, bind_ok, hslot_ok, hd.unitOk, hv4_sl, hcast_sl, releasedCache, hrel_ok]
  have hheld_ok :
      Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held
        mem s = ok (some hd.u) := by
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held
    have hnge_idx : ¬ (hd.idx >= s.reasm.count) := by have := hd.idxLt; scalar_tac
    simp only [hd.holdingEq, hnge_idx, ↓reduceIte, hss, bind_ok, hidx_ok, hd.unitOk, hv4_sl, hcast_sl, hd.heldOk]
  obtain ⟨ev_comp, u', hstep_comp, hcomp_bel, hcomp_abv, hcomp_up, hcomp_dwn, hcomp_tm, hru_comp⟩ :=
    hd.completed_step s.host.now.val
  have hrun_comp := Machines.Rfc.Runs.snoc hrun hstep_comp
  have hnow_comp : s.host.now.val = r.latest (l ++ [ev_comp]) := by
    rw [latest_append, ← hnow_eq]
    rcases hcomp_tm with htn | hts
    · rw [latest_singleton_none _ _ htn]; simp
    · rw [latest_singleton_some _ _ _ hts, Nat.max_self]
  constructor
  · let ev_drop : Whole.Ev := .releaseHeld s.host.now.val hd.k (some (wire hd.unit.val, castOf hd.cast))
    have hstep_drop := hd.released_step s.host.now.val
    have hrun_drop := Machines.Rfc.Runs.snoc hrun hstep_drop
    have hkept_drop := kept_step (xs := [.released]) hrun_drop hkept
      (by simp [Machines.Calls.tookBelow, ev_drop, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, ev_drop, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, ev_drop, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, ev_drop, Whole.whole, Machines.Rfc.ofSteps])
    have hat_ev : r.At (r.clock l now) [ev_drop] := by
      intro x hx t' ht'; simp only [List.mem_singleton] at hx; subst hx
      simp only [r, ev_drop, Whole.whole, Machines.Rfc.ofSteps, Option.some.injEq] at ht'
      rw [← ht', hclk_eq]
    refine ⟨{ host := { s.host with pmtu4 := slots }, reasm := r' }, [ev_drop], hrel_none,
      ⟨q_filt, hrun_drop, hinv_r', hinv6_filt, hkept_drop, ?_⟩, hat_ev,
      onTime_of_runs_sound mem c e4 e6 g4 g6 _ l _ q q_filt hrun (held_sound hrun hd.memQ hd.finished hd.hostInv.sound) hrun_drop hinv_r'.toIpInv0 _ hat_ev⟩
    · show s.host.now.val = r.latest (l ++ [ev_drop])
      rw [latest_append, latest_singleton_some _ _ s.host.now.val rfl, ← hnow_eq, Nat.max_self]
  · refine ⟨some hd.u, hheld_ok, fun x hx => ?_⟩
    injection hx with hx; subst hx
    constructor
    · have hkept_up := kept_step (xs := [.up (.record hd.u)]) hrun_comp hkept
        (by simp [Machines.Calls.tookBelow, r, hcomp_bel])
        (by simp [Machines.Calls.tookAbove, r, hcomp_abv])
        (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, r, hcomp_up, readUp4_to_reading hd.u u' hru_comp])
        (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, r, hcomp_dwn])
      have hat_ev : r.At (r.clock l now) [ev_comp] := by
        intro y hy t' ht'
        simp only [List.mem_singleton] at hy; subst hy
        rcases hcomp_tm with htn | hts
        · rw [htn] at ht'; cases ht'
        · rw [hts, Option.some.injEq] at ht'; rw [← ht', hclk_eq]
      refine ⟨{ host := { s.host with pmtu4 := slots }, reasm := r' }, [ev_comp], hrel_none,
        ⟨q_filt, hrun_comp, hinv_r', hinv6_filt, hkept_up, hnow_comp⟩, hat_ev,
        onTime_of_runs_sound mem c e4 e6 g4 g6 _ l _ q q_filt hrun
          (held_sound hrun hd.memQ hd.finished hd.hostInv.sound) hrun_comp hinv_r'.toIpInv0 _ hat_ev⟩
    · intro why hbu
      have hcases :
          (∃ pr dg which, hd.u = .Upward (.Transport pr dg) ∧
            (why = .Neither (.Upward (.Transport pr dg)) ∧ which = Refused.Protocol ∨
             why = .Refused ⟨dg⟩ ∧ which = Refused.Port)) ∨
          (∃ pr er, hd.u = .Upward (.Error pr er) ∧ why = .Neither (.Upward (.Error pr er))) := by
        cases hu_eq : hd.u with
        | ProbeDue _ _ => rw [hu_eq] at hru_comp; cases hru_comp
        | Upward up =>
          rw [hu_eq] at hbu
          cases up with
          | Transport pr dg =>
            left; rcases hbu with rfl | ⟨pr', dg', heq, rfl⟩
            · exact ⟨pr, dg, .Protocol, rfl, Or.inl ⟨rfl, rfl⟩⟩
            · injection heq with h1; injection h1 with _ h2; subst h2
              exact ⟨pr, dg, .Port, rfl, Or.inr ⟨rfl, rfl⟩⟩
          | Error pr er =>
            right; rcases hbu with rfl | ⟨_, _, heq, _⟩
            · exact ⟨pr, er, rfl, rfl⟩
            · cases heq
      rcases hcases with ⟨pr, dg, which, hu_eq, hwhich⟩ | ⟨pr, er, hu_eq, hwhy_eq⟩
      · obtain ⟨hdg_w, hdg_cast⟩ := hd.transportEq pr dg hu_eq
        have hhr_ok :
            Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
              mem s why = ok (some which) := by
          unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
          rcases hwhich with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (simp only [refusal_of, bind_ok]; rfl)
        have htick_eq : Host.tick mem s.host now = ok (s.host.now, s.host) := by
          rw [host_tick_spec]
          have hng : ¬ (callNow now > s.host.now) := fun hgt => by
            have h1 : s.host.now.val < (callNow now).val := hgt
            rw [callNow_val] at h1; omega
          simp [hng]
        have hslot_ok : reasm.Reassembly.slot mem s.reasm hd.idx = ok (ss.val[hd.idx.val]'hvl) := by
          unfold reasm.Reassembly.slot; rw [hss, bind_ok, hidx_ok]
        have noIcmp : v4Protocol (wire hd.unit.val) ≠ 1 := by
          rcases hd.outcome with ⟨notIcmp, _⟩ | ⟨_, _, _, _, ⟨pr', e, rfl, up⟩, _⟩
          · exact notIcmp
          · rw [hu_eq] at up; cases up
        have invBeforeRefuse : IpInv mem c e4 e6 g4 g6 { host := s.host, reasm := r' } q_filt := by
          simpa only [noChange noIcmp] using hinv_r'
        obtain ⟨h', owe, hrf_ok, hstep_rf, hinv_rf, _, hnow_rf⟩ :=
          v4_refused_spec mem c e4 e6 g4 g6 { host := s.host, reasm := r' } q_filt invBeforeRefuse
            s.host.now s.host.now.val hd.cast hd.unit which
        have hrel_ok_full :
            Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now (some (some which)) =
              ok { host := h', reasm := r' } := by
          unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
          have hlt_idx : hd.idx < s.reasm.count := hd.idxLt
          simp only [hd.holdingEq, hlt_idx, ↓reduceIte, htick_eq, bind_ok]
          simp only [hslot_ok, bind_ok, hd.unitOk, hv4_sl, hcast_sl, hrel_ok]
          change (do let h ← v4.refused mem s.host s.host.now hd.cast hd.unit which; ok ({ host := h, reasm := r' } : Ip M A4 A6 R4 R6 Sl Re Ms Mb)) = _
          rw [hrf_ok, bind_tc_ok]
        let hb : Whole.HandBack := match which with | .Protocol => .noTransport | .Port => .noPort
        let ev_rf : Whole.Ev := .handBack4 s.host.now.val (wire hd.unit.val) (castOf hd.cast) hb owe
        let q_fin : Whole.State := { q_filt with owed := q_filt.owed ++ owe }
        have hrun_fin : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
            (l ++ [ev_comp, ev_rf]) q_fin := by
          rw [show l ++ [ev_comp, ev_rf] = (l ++ [ev_comp]) ++ [ev_rf] by simp]
          cases which <;> exact .snoc hrun_comp hstep_rf
        have habv_rf : RfcFormIpReading.ipReading.above (Machines.Calls.ups h ++ [.record hd.u]) (.refusal why) =
            .handBack (wire hd.unit.val) (castOf hd.cast) hb := by
          rcases hwhich with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp [RfcFormIpReading.ipReading, ipWire_eq_wire, ipCastOf_eq, hdg_w, hdg_cast, hb]
        have hkept_fin := kept_step (xs := [.up (.record hd.u), .above (.refusal why)]) hrun_fin hkept
          (by rw [List.flatMap_cons, List.flatMap_singleton]; rw [hcomp_bel]
              simp [Machines.Calls.tookBelow, ev_rf, Whole.whole, Machines.Rfc.ofSteps])
          (by rw [List.flatMap_cons, List.flatMap_singleton]; rw [hcomp_abv]
              simp [Machines.Calls.tookAbove, ev_rf, Whole.whole, Machines.Rfc.ofSteps, habv_rf])
          (by rw [List.flatMap_cons, List.flatMap_singleton]; rw [hcomp_up]
              simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil,
                ev_rf, Whole.whole, Machines.Rfc.ofSteps, readUp4_to_reading hd.u u' hru_comp])
          (by rw [List.flatMap_cons, List.flatMap_singleton]; rw [hcomp_dwn]
              simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil,
                ev_rf, Whole.whole, Machines.Rfc.ofSteps])
        have hat_ev : r.At (r.clock l now) [ev_comp, ev_rf] := by
          intro y hy t' ht'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · rcases hcomp_tm with htn | hts
            · rw [htn] at ht'; cases ht'
            · rw [hts, Option.some.injEq] at ht'; rw [← ht', hclk_eq]
          · simp only [r, ev_rf, Whole.whole, Machines.Rfc.ofSteps, Option.some.injEq] at ht'; rw [← ht', hclk_eq]
        refine ⟨some which, hhr_ok, { host := h', reasm := r' }, [ev_comp, ev_rf], hrel_ok_full,
          ⟨q_fin, hrun_fin, hinv_rf, hinv6_filt, hkept_fin, ?_⟩, hat_ev,
          onTime_of_runs_sound mem c e4 e6 g4 g6 _ l _ q q_fin hrun (held_sound hrun hd.memQ hd.finished hd.hostInv.sound) hrun_fin hinv_rf.toIpInv0 _ hat_ev⟩
        · show h'.now.val = r.latest (l ++ [ev_comp, ev_rf])
          rw [hnow_rf, show l ++ [ev_comp, ev_rf] = (l ++ [ev_comp]) ++ [ev_rf] by simp,
            latest_append, ← hnow_comp, latest_singleton_some _ _ s.host.now.val rfl, Nat.max_self]
      · subst hwhy_eq
        have hhr_ok :
            Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
              mem s (.Neither (.Upward (.Error pr er))) = ok none := by
          unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
          simp only [refusal_of, bind_ok]
        let ev_rf : Whole.Ev := .handBack4 s.host.now.val [] .unicast .noTransport []
        have hstep_rf : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q_filt ev_rf q_filt :=
          ⟨Or.inl rfl, by cases q_filt; simp⟩
        have hrun_fin : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
            (l ++ [ev_comp, ev_rf]) q_filt := by
          rw [show l ++ [ev_comp, ev_rf] = (l ++ [ev_comp]) ++ [ev_rf] by simp]
          exact .snoc hrun_comp hstep_rf
        have hkept_fin := kept_step (xs := [.up (.record hd.u), .above (.refusal (.Neither (.Upward (.Error pr er))))]) hrun_fin hkept
          (by rw [List.flatMap_cons, List.flatMap_singleton]; rw [hcomp_bel]
              simp [Machines.Calls.tookBelow, ev_rf, Whole.whole, Machines.Rfc.ofSteps])
          (by rw [List.flatMap_cons, List.flatMap_singleton]; rw [hcomp_abv]
              simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, ev_rf, Whole.whole, Machines.Rfc.ofSteps])
          (by rw [List.flatMap_cons, List.flatMap_singleton]; rw [hcomp_up]
              simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil,
                ev_rf, Whole.whole, Machines.Rfc.ofSteps, readUp4_to_reading hd.u u' hru_comp])
          (by rw [List.flatMap_cons, List.flatMap_singleton]; rw [hcomp_dwn]
              simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil,
                ev_rf, Whole.whole, Machines.Rfc.ofSteps])
        have hat_ev : r.At (r.clock l now) [ev_comp, ev_rf] := by
          intro y hy t' ht'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · rcases hcomp_tm with htn | hts
            · rw [htn] at ht'; cases ht'
            · rw [hts, Option.some.injEq] at ht'; rw [← ht', hclk_eq]
          · simp only [r, ev_rf, Whole.whole, Machines.Rfc.ofSteps, Option.some.injEq] at ht'; rw [← ht', hclk_eq]
        refine ⟨none, hhr_ok, { host := { s.host with pmtu4 := slots }, reasm := r' }, [ev_comp, ev_rf], hrel_some_none,
          ⟨q_filt, hrun_fin, hinv_r', hinv6_filt, hkept_fin, ?_⟩, hat_ev,
          onTime_of_runs_sound mem c e4 e6 g4 g6 _ l _ q q_filt hrun (held_sound hrun hd.memQ hd.finished hd.hostInv.sound) hrun_fin hinv_r'.toIpInv0 _ hat_ev⟩
        · show s.host.now.val = r.latest (l ++ [ev_comp, ev_rf])
          rw [show l ++ [ev_comp, ev_rf] = (l ++ [ev_comp]) ++ [ev_rf] by simp,
            latest_append, ← hnow_comp, latest_singleton_some _ _ s.host.now.val rfl, Nat.max_self]

private theorem held_v4_onTime {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb} {q q0 : Whole.State} {l0 es : List Whole.Ev}
    (hrun0 : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) l0 q0)
    (hsound0 : ∀ k r, (k, r) ∈ q0.reasm → (¬ ∃ n z, Finished r n z) → IpLayerRuns.Sound r)
    (hrun : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) (l0 ++ es) q)
    (hd : V4HeldData mem c e4 e6 g4 g6 s q) (t : Nat)
    (hat : (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).At t es) :
    Machines.Calls.OnTime (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices) l0 es t t := by
  intro hrec
  obtain ⟨hlog, hno⟩ := not_overdue_of_recoverable_sound c e4 e6 g4 g6 l0 q0 hrun0 hsound0 t hrec
  obtain ⟨hlog', hno'⟩ := IpLayerRuns.onTime_extend hrun0 hrun hlog hno
    (fun e he => by
      cases hte : (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time e with
      | none => exact Or.inl rfl
      | some te => exact Or.inr (by rw [hat e he te hte]))
  obtain ⟨slots, _, cacheRead, floor, _⟩ := hd.released_cache
  let q_filt := hd.releasedState
  let observed := { s with host.pmtu4 := slots }
  have observedInv : IpInv0 mem c e4 e6 g4 g6 observed q_filt :=
    { hd.hostInv with pmtu4 := ⟨cacheRead.symm, floor⟩ }
  obtain ⟨ev_comp, _, hstep_comp, below, above, _, _, htm_c, _⟩ := hd.completed_step t
  have hown_c : (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).Own ev_comp := ⟨below, above⟩
  have hrun_comp := Machines.Rfc.Runs.snoc hrun hstep_comp
  obtain ⟨hlog2, hno2⟩ := IpLayerRuns.onTime_extend hrun hrun_comp hlog' hno'
    (es := [ev_comp]) (fun e he => by simp only [List.mem_singleton] at he; subst he; exact htm_c)
  obtain ⟨ext, hown, hfrom, hfin, hlogf⟩ :=
    recoverable_of_not_overdue mem c e4 e6 g4 g6 observed _ q_filt hrun_comp observedInv hlog2 t hno2
  refine ⟨ev_comp :: ext, ?_, ?_, by simpa [List.append_assoc] using hfin, by simpa [List.append_assoc] using hlogf⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | h2
    · exact hown_c
    · exact hown e h2
  · intro e he t' ht'
    rcases List.mem_cons.mp he with rfl | h2
    · rcases htm_c with htn | hts
      · rw [htn] at ht'; cases ht'
      · rw [hts, Option.some.injEq] at ht'; omega
    · exact hfrom e h2 t' ht'

private theorem walkFrom_cfg6 (cfg : HostConfig) (q : Whole.State) (p : Bytes)
    (limit nh position field : Nat) (first : Bool) :
    walkFrom (q.cfg6 cfg) p limit nh position field first =
      walkFrom cfg p limit nh position field first := by
  have options_eq : ∀ group hop fuel position finish,
      options (q.cfg6 cfg) p group hop fuel position finish =
        options cfg p group hop fuel position finish := by
    intro group hop fuel
    induction fuel with
    | zero => intros; rfl
    | succ fuel ih =>
      intro position finish
      simp only [options, ih]
      rfl
  have walk_eq : ∀ group fuel nh position field first,
      walk (q.cfg6 cfg) p limit group fuel nh position field first =
        walk cfg p limit group fuel nh position field first := by
    intro group fuel
    induction fuel with
    | zero => intros; rfl
    | succ fuel ih =>
      intro nh position field first
      simp only [walk, options_eq, ih]
      rfl
  exact walk_eq _ _ _ _ _ _

private theorem accepted6_cfg6 (cfg : HostConfig) (q : Whole.State) (p : Bytes)
    (protocol position : Nat) : Accepted6 (q.cfg6 cfg) p protocol position ↔
      Accepted6 cfg p protocol position := by
  unfold Accepted6
  rw [walkFrom_cfg6]
  rfl

theorem heldThen_v6_entries {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (zeroOk : FictionetSpec.Ip.Host.Zero → Prop)
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb} {q : Whole.State} {l : List Whole.Ev} {h : List IpEv}
    (now : U64)
    (hrun : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) l q)
    (hkept : Machines.Calls.Kept (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices) RfcFormIpReading.ipReading l h)
    (hnow_eq : s.host.now.val = (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).latest l)
    (hnow_ge : min now.val (U64.max - 1) ≤ s.host.now.val)
    (hd : V6HeldStoredData mem c e4 e6 g4 g6 s q)
    (remainder : ReasmV6Entries zeroOk (q.reasm.filter (fun e => decide (e.1 ≠ hd.k)))) :
    Machines.Calls.HeldThen
      (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem)
      (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices) RfcFormIpReading.ipBackUp
      (IpRelEntries mem c e4 e6 g4 g6 zeroOk) s l h now := by
  set r := Whole.whole (hostOf c e4 e6 g4 g6) ipChoices
  have hclk_eq : r.clock l now = s.host.now.val := by
    simp only [Machines.Rfc.clock, Machines.callTime, r, ← hnow_eq]; omega
  obtain ⟨r', hrel_ok, hrinv', hcnt_r', hdm_r', hhold_r'⟩ :=
    reasm_release_spec mem (hostOf c e4 e6 g4 g6) s.reasm
      (q.reasm.filter (fun e => decide (e.1 ≠ hd.k))) hd.idx hd.k hd.heldInv
  let q_filt : Whole.State := { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ hd.k)), held := none }
  have hinv_r' : IpInv mem c e4 e6 g4 g6 { host := s.host, reasm := r' } q_filt :=
    { memLaws := hd.hostInv.memLaws, cfgEq := hd.hostInv.cfgEq, cfgOk := hd.hostInv.cfgOk,
      pmax := hd.hostInv.pmax, addr4 := hd.hostInv.addr4, addr6 := hd.hostInv.addr6,
      groups4 := hd.hostInv.groups4, groups6 := hd.hostInv.groups6,
      last4 := hd.hostInv.last4, last4Redir := hd.hostInv.last4Redir, last6 := hd.hostInv.last6,
      reasm := hrinv', reasmV4Ok := hd.hostInv.reasmV4Ok, owed := hd.hostInv.owed,
      icmpCountHalf := hd.hostInv.icmpCountHalf, icmpSize := hd.hostInv.icmpSize,
      owedOk := hd.hostInv.owedOk, limit := hd.hostInv.limit, limit4 := hd.hostInv.limit4,
      limitNow := hd.hostInv.limitNow, paths := hd.hostInv.paths,
      sent4Atomic := hd.hostInv.sent4Atomic, heldNone := rfl, holdNone := hhold_r',
      defaults := hd.hostInv.defaults,
      frozen := ⟨hd.hostInv.frozen.1.trans (by rw [hcnt_r']), hd.hostInv.frozen.2.1,
        by show _ ≤ r'.data_max.val + 20; rw [hdm_r']; exact hd.hostInv.frozen.2.2⟩,
      sound := hd.hostInv.sound, v4Live := hd.hostInv.v4Live, pmtu := hd.hostInv.pmtu,
      pmtu4 := hd.hostInv.pmtu4, acquiring4 := hd.hostInv.acquiring4 }
  have hinv6_filt : ReasmV6Entries zeroOk q_filt.reasm := remainder
  have hlt_hold : s.reasm.holding < s.reasm.count := by rw [hd.holdingEq]; exact hd.idxLt
  -- The records after the release: the PMTU records the entries `t` stand for.
  let qN : Std.Array Pmtu6 61#usize → Whole.State := fun t =>
    { q_filt with paths := { q.paths with paths := IpLayerPmtu.pmtuPaths t.val } }
  have hkp : ({ q.paths with paths := IpLayerPmtu.pmtuPaths s.host.pmtu6.val } : HostPaths) = q.paths := by
    have hpm : q.paths.paths = IpLayerPmtu.pmtuPaths s.host.pmtu6.val := hd.hostInv.pmtu.1
    rw [← hpm]
  have hqN_keep : qN s.host.pmtu6 = q_filt := by
    show ({ q_filt with paths := { q.paths with paths := IpLayerPmtu.pmtuPaths s.host.pmtu6.val } } :
      Whole.State) = q_filt
    rw [hkp]
  obtain ⟨ss, bs, hss, _, _, _, _, _, _⟩ := hd.heldInv.wf.memSlices
  obtain ⟨hvl, hv6_sl, hcast_sl⟩ := hd.slotV6 ss hss
  have hidx_ok : Slice.index_usize ss hd.idx = ok (ss.val[hd.idx.val]'hvl) := by
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec ss hd.idx (by simpa [Slice.length] using hvl))
    rw [hx, hxv]
  have hslot_ok : reasm.Reassembly.slot mem s.reasm hd.idx = ok (ss.val[hd.idx.val]'hvl) := by
    unfold reasm.Reassembly.slot; rw [hss, bind_ok, hidx_ok]
  have hheld_ok :
      Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held
        mem s = ok (some hd.u) := by
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held
    have hnge_idx : ¬ (hd.idx >= s.reasm.count) := by have := hd.idxLt; scalar_tac
    simp only [hd.holdingEq, hnge_idx, ↓reduceIte, hss, bind_ok, hidx_ok, hd.unitOk, hv6_sl, hcast_sl, hd.heldOk]
  -- What the unit is: it decides what `v6.released` does to the PMTU entries, the event that
  -- hands it up, and the event that lets it go untaken; both events lower a path for a
  -- Packet Too Big (RFC 8201 4), at the host's clock.
  obtain ⟨t, hrelsd, htab, ev_comp, u', hstep_comp, hcomp_bel, hcomp_abv, hcomp_up, hcomp_dwn, hcomp_tm,
      hru_comp, hstep_drop, htr6_opt⟩ :
      ∃ t : Std.Array Pmtu6 61#usize,
        v6.released mem s.host hd.unit = ok { s.host with pmtu6 := t } ∧
        IpLayerPmtu.TableOk c.mtu.val t.val ∧
        ∃ ev_comp u',
        Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q ev_comp (qN t) ∧
        r.below ev_comp = [] ∧ r.above ev_comp = [] ∧ r.up ev_comp = [u'] ∧ r.down ev_comp = [] ∧
        (r.time ev_comp = none ∨ r.time ev_comp = some s.host.now.val) ∧
        ReadUp6 hd.u u' ∧
        Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.releaseHeld s.host.now.val hd.k) (qN t) ∧
        (∀ pr' dg', hd.u = .Upward (.Transport pr' dg') →
          wire dg'.packet.val = wire hd.unit.val ∧ dg'.link = hd.cast ∧
          (∃ pr0 pos0, Accepted6 (hostOf c e4 e6 g4 g6) (wire hd.unit.val) pr0 pos0) ∧
          limit6 (wire hd.unit.val) ≤ U32.max ∧ t = s.host.pmtu6) := by
    obtain ⟨sv, dv, iv, hk6⟩ := hd.kV6
    rcases hd.outcome with ⟨pr, rec6, hrecv, hno58, hru, htr_eq, hkeep⟩ |
      ⟨pos, out, pr, x, hacc58, hrecv, hru, hans, hrel6, hreads⟩
    · refine ⟨s.host.pmtu6, hkeep mem s.host, hd.hostInv.pmtu.2,
        .completeReasm6 hd.k (wire hd.unit.val) (hd.cast != .Unicast) (.transport pr rec6),
        .upward (.transport pr rec6), ?_, rfl, rfl, rfl, rfl, Or.inl rfl, hru, ?_, ?_⟩
      · rw [hqN_keep]
        exact ⟨hd.r, hd.n, hd.z, hd.body, hd.code, hd.memQ, hd.kV6, hd.notAbandoned, hd.notTooLong,
          hd.finished, hd.reasmBody, hd.reasmEcn, hd.fullEq, hd.linkEq, hrecv, hno58, by simp [q_filt, hd.heldEq]⟩
      · rw [hqN_keep]
        refine ⟨hd.heldEq, hd.r, hd.n, hd.z, q.paths, q.pmtu4, hd.memQ, hd.finished, ?_,
          by simp [HeldReleasedCache4, hk6], rfl⟩
        rw [hk6]
        refine ⟨hd.body, hd.code, hd.reasmBody, hd.reasmEcn, Or.inr ⟨?_, rfl⟩⟩
        rintro ⟨_, _, _, _, p', hacc', _⟩
        rw [← hd.fullEq] at hacc'
        exact hno58 ⟨p', (accepted6_cfg6 _ q _ _ _).mp hacc'⟩
      · intro pr' dg' hu_eq
        obtain ⟨hw, hc, hlim⟩ := htr_eq pr' dg' hu_eq
        obtain ⟨pos0, hacc0, _⟩ := hrecv
        exact ⟨hw, hc, ⟨pr, pos0, hacc0⟩, hlim, rfl⟩
    · obtain ⟨t, hrelsd, htab, hpaths⟩ := hrel6 mem { host := s.host, reasm := r' } q_filt hinv_r'.toIpInv0
      have hout_ne_none : out ≠ .none := by
        intro h; rw [h] at hru
        cases hu : hd.u with
        | ProbeDue _ _ => rw [hu] at hru; cases hru
        | Upward up => rw [hu] at hru; cases up <;> cases hru
      have hup_eq : r.up (.completeReasmIcmp6 s.host.now.val hd.k (wire hd.unit.val) (hd.cast != .Unicast) out (.toUpperLayer pr x) []) = [.upward out] := by
        cases out with
        | none => exact absurd rfl hout_ne_none
        | transport _ _ | error _ _ => rfl
      have hst : ∀ sent6 : List (List UInt8 × List UInt8),
          (fun y : Icmp6Message => match y with
           | .packetTooBig mtu' q0 => TooBigReceived6 (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths s.host.now.val
               (Whole.key6 q0) mtu'.toNat (decide ((source6 q0, destination6 q0) ∈ sent6))
               { q.paths with paths := IpLayerPmtu.pmtuPaths t.val }
           | _ => ({ q.paths with paths := IpLayerPmtu.pmtuPaths t.val } : HostPaths) = q.paths) x := by
        intro sent6
        cases x with
        | packetTooBig mtu' q0 => exact hpaths _
        | _ => simp only at hpaths ⊢; rw [hpaths]; exact hkp
      refine ⟨t, hrelsd, htab,
        .completeReasmIcmp6 s.host.now.val hd.k (wire hd.unit.val) (hd.cast != .Unicast) out (.toUpperLayer pr x) [],
        .upward out, ?_, rfl, rfl, hup_eq, rfl, Or.inr rfl, hru, ?_, ?_⟩
      · exact ⟨hd.r, hd.n, hd.z, hd.body, hd.code, hd.memQ, hd.kV6, hd.notAbandoned, hd.notTooLong,
          hd.finished, hd.reasmBody, hd.reasmEcn, hd.fullEq, hd.linkEq, hrecv, pos,
          { q.paths with paths := IpLayerPmtu.pmtuPaths t.val }, q.sent6Frag,
          hacc58, hans q s.host.now.val q.paths _ q.sent6 q.sent6Frag (hst q.sent6),
          by simp [qN, q_filt, hd.heldEq]⟩
      · refine ⟨hd.heldEq, hd.r, hd.n, hd.z, { q.paths with paths := IpLayerPmtu.pmtuPaths t.val },
          q.pmtu4, hd.memQ, hd.finished, ?_, by simp [HeldReleasedCache4, hk6], rfl⟩
        rw [hk6]
        refine ⟨hd.body, hd.code, hd.reasmBody, hd.reasmEcn, ?_⟩
        rw [← hd.fullEq]
        have hst' := hst q.sent6
        cases x with
        | packetTooBig mtu' q0 =>
          exact Or.inl ⟨mtu', q0, ⟨hd.notAbandoned, hd.notTooLong, pos, (accepted6_cfg6 _ q _ _ _).mpr hacc58, hreads.2, hreads.1⟩, hst'⟩
        | _ =>
          refine Or.inr ⟨?_, hst'⟩
          rintro ⟨_, _, _, _, p', hacc', _, hmean'⟩
          have hw1 := ((accepted6_cfg6 _ q _ _ _).mp hacc').2.2
          rw [hacc58.2.2] at hw1
          injection hw1 with _ hp
          subst hp
          rw [hreads.1] at hmean'
          cases hmean'
      · intro pr' dg' hu_eq
        exfalso
        rw [hu_eq] at hru
        cases out with
        | none => cases hru
        | error _ _ => cases hru
        | transport _ _ => cases hrecv
  have hinv_new : IpInv mem c e4 e6 g4 g6 { host := { s.host with pmtu6 := t }, reasm := r' } (qN t) :=
    ipInv_with_pmtu hinv_r' t htab
  have hinv6_new : ReasmV6Entries zeroOk (qN t).reasm := remainder
  have hrel_none : Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now none =
      ok { host := { s.host with pmtu6 := t }, reasm := r' } := by
    unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
    have hlt_idx : hd.idx < s.reasm.count := hd.idxLt
    simp only [hd.holdingEq, hlt_idx, ↓reduceIte, bind_ok, hslot_ok, hd.unitOk, hv6_sl, hrelsd, hrel_ok]
  have hrel_some_none : Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now (some none) =
      ok { host := { s.host with pmtu6 := t }, reasm := r' } := by
    unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
    have hlt_idx : hd.idx < s.reasm.count := hd.idxLt
    simp only [hd.holdingEq, hlt_idx, ↓reduceIte, bind_ok, hslot_ok, hd.unitOk, hv6_sl, hrelsd, hrel_ok]
  have hrun_comp := Machines.Rfc.Runs.snoc hrun hstep_comp
  have hnow_comp : s.host.now.val = r.latest (l ++ [ev_comp]) := by
    rw [latest_append, ← hnow_eq]
    rcases hcomp_tm with htn | hts
    · rw [latest_singleton_none _ _ htn]; simp
    · rw [latest_singleton_some _ _ _ hts, Nat.max_self]
  constructor
  · let ev_drop : Whole.Ev := .releaseHeld s.host.now.val hd.k
    have hrun_drop := Machines.Rfc.Runs.snoc hrun hstep_drop
    have hkept_drop := kept_step (xs := [.released]) hrun_drop hkept
      (by simp [Machines.Calls.tookBelow, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, Whole.whole, Machines.Rfc.ofSteps])
    have hat_ev : r.At (r.clock l now) [ev_drop] := by
      intro x hx t' ht'; simp only [List.mem_singleton] at hx; subst hx
      simp only [r, ev_drop, Whole.whole, Machines.Rfc.ofSteps, Option.some.injEq] at ht'
      rw [← ht', hclk_eq]
    refine ⟨{ host := { s.host with pmtu6 := t }, reasm := r' }, [ev_drop], hrel_none,
      ⟨qN t, hrun_drop, hinv_new, hinv6_new, hkept_drop, ?_⟩, hat_ev,
      onTime_of_runs_sound mem c e4 e6 g4 g6 _ l _ q (qN t) hrun
        (held_sound hrun hd.memQ hd.finished hd.hostInv.sound) hrun_drop hinv_new.toIpInv0 _ hat_ev⟩
    · show s.host.now.val = r.latest (l ++ [ev_drop])
      rw [latest_append, latest_singleton_some _ _ s.host.now.val rfl, ← hnow_eq, Nat.max_self]
  · refine ⟨some hd.u, hheld_ok, fun x hx => ?_⟩
    injection hx with hx; subst hx
    constructor
    · have hkept_up := kept_step (xs := [.up (.record hd.u)]) hrun_comp hkept
        (by simp [Machines.Calls.tookBelow, r, hcomp_bel])
        (by simp [Machines.Calls.tookAbove, r, hcomp_abv])
        (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, r, hcomp_up, readUp6_to_reading hd.u u' hru_comp])
        (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, r, hcomp_dwn])
      have hat_ev : r.At (r.clock l now) [ev_comp] := by
        intro y hy t' ht'
        simp only [List.mem_singleton] at hy; subst hy
        rcases hcomp_tm with htn | hts
        · rw [htn] at ht'; cases ht'
        · rw [hts, Option.some.injEq] at ht'; rw [← ht', hclk_eq]
      refine ⟨{ host := { s.host with pmtu6 := t }, reasm := r' }, [ev_comp], hrel_none,
        ⟨qN t, hrun_comp, hinv_new, hinv6_new, hkept_up, hnow_comp⟩, hat_ev,
        onTime_of_runs_sound mem c e4 e6 g4 g6 _ l _ q (qN t) hrun
          (held_sound hrun hd.memQ hd.finished hd.hostInv.sound) hrun_comp hinv_new.toIpInv0 _ hat_ev⟩
    · intro why hbu
      have hcases :
          (∃ pr dg which, hd.u = .Upward (.Transport pr dg) ∧
            (why = .Neither (.Upward (.Transport pr dg)) ∧ which = Refused.Protocol ∨
             why = .Refused ⟨dg⟩ ∧ which = Refused.Port)) ∨
          (∃ pr er, hd.u = .Upward (.Error pr er) ∧ why = .Neither (.Upward (.Error pr er))) := by
        cases hu_eq : hd.u with
        | ProbeDue _ _ => rw [hu_eq] at hru_comp; cases hru_comp
        | Upward up =>
          rw [hu_eq] at hbu
          cases up with
          | Transport pr dg =>
            left; rcases hbu with rfl | ⟨pr', dg', heq, rfl⟩
            · exact ⟨pr, dg, .Protocol, rfl, Or.inl ⟨rfl, rfl⟩⟩
            · injection heq with h1; injection h1 with _ h2; subst h2
              exact ⟨pr, dg, .Port, rfl, Or.inr ⟨rfl, rfl⟩⟩
          | Error pr er =>
            right; rcases hbu with rfl | ⟨_, _, heq, _⟩
            · exact ⟨pr, er, rfl, rfl⟩
            · cases heq
      rcases hcases with ⟨pr, dg, which, hu_eq, hwhich⟩ | ⟨pr, er, hu_eq, hwhy_eq⟩
      · obtain ⟨hdg_w, hdg_cast, hacc0, hlim32, ht_eq⟩ := htr6_opt pr dg hu_eq
        have hrun_comp' := hrun_comp
        rw [ht_eq, hqN_keep] at hrun_comp'
        have hhr_ok :
            Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
              mem s why = ok (some which) := by
          unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
          rcases hwhich with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (simp only [refusal_of, bind_ok]; rfl)
        have htick_eq : Host.tick mem s.host now = ok (s.host.now, s.host) := by
          rw [host_tick_spec]
          have hng : ¬ (callNow now > s.host.now) := fun hgt => by
            have h1 : s.host.now.val < (callNow now).val := hgt
            rw [callNow_val] at h1; omega
          simp [hng]
        obtain ⟨h', owe, q_fin, hrf_ok, hstep_rf, hinv_rf, hcore_rf, _⟩ :=
          v6_refused_spec mem c e4 e6 g4 g6 { host := s.host, reasm := r' } q_filt s.host.now
            hd.cast hd.unit which hinv_r' rfl hacc0 hlim32
        have hrel_ok_full :
            Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now (some (some which)) =
              ok { host := h', reasm := r' } := by
          unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
          have hlt_idx : hd.idx < s.reasm.count := hd.idxLt
          simp only [hd.holdingEq, hlt_idx, ↓reduceIte, htick_eq, bind_ok]
          simp only [hslot_ok, bind_ok, hd.unitOk, hv6_sl, hcast_sl, hrel_ok]
          change (do let h ← v6.refused mem s.host s.host.now hd.cast hd.unit which; ok ({ host := h, reasm := r' } : Ip M A4 A6 R4 R6 Sl Re Ms Mb)) = _
          rw [hrf_ok, bind_tc_ok]
        let hb : Whole.HandBack := match which with | .Protocol => .noTransport | .Port => .noPort
        let ev_rf : Whole.Ev := .handBack6 s.host.now.val (wire hd.unit.val) (castOf hd.cast) hb owe
        have hrun_fin : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
            (l ++ [ev_comp, ev_rf]) q_fin := by
          rw [show l ++ [ev_comp, ev_rf] = (l ++ [ev_comp]) ++ [ev_rf] by simp]
          cases which <;> exact .snoc hrun_comp' hstep_rf
        have hinv6_fin := reasmV6Entries_of_step hstep_rf (fun _ _ _ _ _ h => by cases h) hinv6_filt
        have habv_rf : RfcFormIpReading.ipReading.above (Machines.Calls.ups h ++ [.record hd.u]) (.refusal why) =
            .handBack (wire hd.unit.val) (castOf hd.cast) hb := by
          rcases hwhich with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp [RfcFormIpReading.ipReading, ipWire_eq_wire, ipCastOf_eq, hdg_w, hdg_cast, hb]
        have hkept_fin := kept_step (xs := [.up (.record hd.u), .above (.refusal why)]) hrun_fin hkept
          (by rw [List.flatMap_cons, List.flatMap_singleton]; dsimp only [r] at hcomp_bel; rw [hcomp_bel]
              simp [Machines.Calls.tookBelow, ev_rf, Whole.whole, Machines.Rfc.ofSteps])
          (by rw [List.flatMap_cons, List.flatMap_singleton]; dsimp only [r] at hcomp_abv; rw [hcomp_abv]
              simp [Machines.Calls.tookAbove, ev_rf, Whole.whole, Machines.Rfc.ofSteps, habv_rf])
          (by rw [List.flatMap_cons, List.flatMap_singleton]; dsimp only [r] at hcomp_up; rw [hcomp_up]
              simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil,
                ev_rf, Whole.whole, Machines.Rfc.ofSteps, readUp6_to_reading hd.u u' hru_comp])
          (by rw [List.flatMap_cons, List.flatMap_singleton]; dsimp only [r] at hcomp_dwn; rw [hcomp_dwn]
              simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil,
                ev_rf, Whole.whole, Machines.Rfc.ofSteps])
        have hnow_rf : h'.now.val = s.host.now.val := by
          have := hcore_rf.now_eq; rw [this]
        have hat_ev : r.At (r.clock l now) [ev_comp, ev_rf] := by
          intro y hy t' ht'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · rcases hcomp_tm with htn | hts
            · rw [htn] at ht'; cases ht'
            · rw [hts, Option.some.injEq] at ht'; rw [← ht', hclk_eq]
          · simp only [r, ev_rf, Whole.whole, Machines.Rfc.ofSteps, Option.some.injEq] at ht'; rw [← ht', hclk_eq]
        refine ⟨some which, hhr_ok, { host := h', reasm := r' }, [ev_comp, ev_rf], hrel_ok_full,
          ⟨q_fin, hrun_fin, hinv_rf, hinv6_fin, hkept_fin, ?_⟩, hat_ev,
          onTime_of_runs_sound mem c e4 e6 g4 g6 _ l _ q q_fin hrun (held_sound hrun hd.memQ hd.finished hd.hostInv.sound) hrun_fin hinv_rf.toIpInv0 _ hat_ev⟩
        · show h'.now.val = r.latest (l ++ [ev_comp, ev_rf])
          rw [hnow_rf, show l ++ [ev_comp, ev_rf] = (l ++ [ev_comp]) ++ [ev_rf] by simp,
            latest_append, ← hnow_comp, latest_singleton_some _ _ s.host.now.val rfl, Nat.max_self]
      · subst hwhy_eq
        have hhr_ok :
            Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
              mem s (.Neither (.Upward (.Error pr er))) = ok none := by
          unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
          simp only [refusal_of, bind_ok]
        let ev_rf : Whole.Ev := .handBack4 s.host.now.val [] .unicast .noTransport []
        have hstep_rf : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices (qN t) ev_rf (qN t) :=
          ⟨Or.inl rfl, by rw [List.append_nil]⟩
        have hrun_fin : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
            (l ++ [ev_comp, ev_rf]) (qN t) := by
          rw [show l ++ [ev_comp, ev_rf] = (l ++ [ev_comp]) ++ [ev_rf] by simp]
          exact .snoc hrun_comp hstep_rf
        have hkept_fin := kept_step (xs := [.up (.record hd.u), .above (.refusal (.Neither (.Upward (.Error pr er))))]) hrun_fin hkept
          (by rw [List.flatMap_cons, List.flatMap_singleton]; dsimp only [r] at hcomp_bel; rw [hcomp_bel]
              simp [Machines.Calls.tookBelow, ev_rf, Whole.whole, Machines.Rfc.ofSteps])
          (by rw [List.flatMap_cons, List.flatMap_singleton]; dsimp only [r] at hcomp_abv; rw [hcomp_abv]
              simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, ev_rf, Whole.whole, Machines.Rfc.ofSteps])
          (by rw [List.flatMap_cons, List.flatMap_singleton]; dsimp only [r] at hcomp_up; rw [hcomp_up]
              simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil,
                ev_rf, Whole.whole, Machines.Rfc.ofSteps, readUp6_to_reading hd.u u' hru_comp])
          (by rw [List.flatMap_cons, List.flatMap_singleton]; dsimp only [r] at hcomp_dwn; rw [hcomp_dwn]
              simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil,
                ev_rf, Whole.whole, Machines.Rfc.ofSteps])
        have hat_ev : r.At (r.clock l now) [ev_comp, ev_rf] := by
          intro y hy t' ht'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · rcases hcomp_tm with htn | hts
            · rw [htn] at ht'; cases ht'
            · rw [hts, Option.some.injEq] at ht'; rw [← ht', hclk_eq]
          · simp only [r, ev_rf, Whole.whole, Machines.Rfc.ofSteps, Option.some.injEq] at ht'; rw [← ht', hclk_eq]
        refine ⟨none, hhr_ok, { host := { s.host with pmtu6 := t }, reasm := r' }, [ev_comp, ev_rf], hrel_some_none,
          ⟨qN t, hrun_fin, hinv_new, hinv6_new, hkept_fin, ?_⟩, hat_ev,
          onTime_of_runs_sound mem c e4 e6 g4 g6 _ l _ q (qN t) hrun (held_sound hrun hd.memQ hd.finished hd.hostInv.sound) hrun_fin hinv_new.toIpInv0 _ hat_ev⟩
        · show s.host.now.val = r.latest (l ++ [ev_comp, ev_rf])
          rw [show l ++ [ev_comp, ev_rf] = (l ++ [ev_comp]) ++ [ev_rf] by simp,
            latest_append, ← hnow_comp, latest_singleton_some _ _ s.host.now.val rfl, Nat.max_self]

#print axioms heldThen_v6_entries

/-- Native held delivery, release and refusal retain stored fragment facts.
The run and current host invariant are supplied by the actual caller. -/
theorem heldThen_v6_stored {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb} {q : Whole.State} {l : List Whole.Ev} {h : List IpEv}
    (now : U64)
    (hrun : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) l q)
    (hkept : Machines.Calls.Kept (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices) RfcFormIpReading.ipReading l h)
    (hnow_eq : s.host.now.val = (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).latest l)
    (hnow_ge : min now.val (U64.max - 1) ≤ s.host.now.val)
    (hd : V6HeldStoredData mem c e4 e6 g4 g6 s q) :
    Machines.Calls.HeldThen
      (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem)
      (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices) RfcFormIpReading.ipBackUp
      (IpRelEntries mem c e4 e6 g4 g6 (V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6)))) s l h now :=
  heldThen_v6_entries mem c e4 e6 g4 g6 _ now hrun hkept hnow_eq hnow_ge hd hd.reasm6Stored

private theorem heldThen_v6 {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb} {q : Whole.State} {l : List Whole.Ev} {h : List IpEv}
    (now : U64)
    (hrun : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) l q)
    (hkept : Machines.Calls.Kept (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices) RfcFormIpReading.ipReading l h)
    (hnow_eq : s.host.now.val = (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).latest l)
    (hnow_ge : min now.val (U64.max - 1) ≤ s.host.now.val)
    (hd : V6HeldData mem c e4 e6 g4 g6 s q) :
    Machines.Calls.HeldThen
      (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem)
      (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices) RfcFormIpReading.ipBackUp
      (IpRelCore mem c e4 e6 g4 g6) s l h now :=
  heldThen_v6_entries mem c e4 e6 g4 g6 _ now hrun hkept hnow_eq hnow_ge hd.toV6HeldStoredData hd.reasm6Inv

#print axioms heldThen_v6_stored

private theorem held_v6_onTime {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb} {q q0 : Whole.State} {l0 es : List Whole.Ev}
    (hrun0 : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) l0 q0)
    (hsound0 : ∀ k r, (k, r) ∈ q0.reasm → (¬ ∃ n z, Finished r n z) → IpLayerRuns.Sound r)
    (hrun : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) (l0 ++ es) q)
    (hd : V6HeldData mem c e4 e6 g4 g6 s q) (t : Nat) (ht : t = s.host.now.val)
    (hat : (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).At t es) :
    Machines.Calls.OnTime (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices) l0 es t t := by
  intro hrec
  obtain ⟨hlog, hno⟩ := not_overdue_of_recoverable_sound c e4 e6 g4 g6 l0 q0 hrun0 hsound0 t hrec
  obtain ⟨hlog', hno'⟩ := IpLayerRuns.onTime_extend hrun0 hrun hlog hno
    (fun e he => by
      cases hte : (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time e with
      | none => exact Or.inl rfl
      | some te => exact Or.inr (by rw [hat e he te hte]))
  let q_filt : Whole.State := { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ hd.k)), held := none }
  have hkp : ({ q.paths with paths := IpLayerPmtu.pmtuPaths s.host.pmtu6.val } : HostPaths) = q.paths := by
    have hpm : q.paths.paths = IpLayerPmtu.pmtuPaths s.host.pmtu6.val := hd.hostInv.pmtu.1
    rw [← hpm]
  obtain ⟨ev_comp, sN, qN, hstep_comp, hinvN, hown_c, htm_c⟩ :
      ∃ (ev_comp : Whole.Ev) (sN : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (qN : Whole.State),
        Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q ev_comp qN ∧
        IpInv0 mem c e4 e6 g4 g6 sN qN ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).Own ev_comp ∧
        ((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev_comp = none ∨
         (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev_comp = some t) := by
    rcases hd.outcome with ⟨pr, rec6, hrecv, hno58, _, _⟩ | ⟨pos, out, pr, x, hacc58, hrecv, _, hans, hrel6, _⟩
    · refine ⟨.completeReasm6 hd.k (wire hd.unit.val) (hd.cast != .Unicast) (.transport pr rec6), s, q_filt,
        ⟨hd.r, hd.n, hd.z, hd.body, hd.code, hd.memQ, hd.kV6, hd.notAbandoned, hd.notTooLong,
          hd.finished, hd.reasmBody, hd.reasmEcn, hd.fullEq, hd.linkEq, hrecv, hno58,
          by simp [q_filt, hd.heldEq]⟩,
        hd.hostInv, ⟨rfl, rfl⟩, Or.inl rfl⟩
    · obtain ⟨tt, _, htab, hpaths⟩ := hrel6 mem s q_filt hd.hostInv
      have hst : (fun y : Icmp6Message => match y with
           | .packetTooBig mtu' q0 => TooBigReceived6 (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths t
               (Whole.key6 q0) mtu'.toNat (decide ((source6 q0, destination6 q0) ∈ q.sent6))
               { q.paths with paths := IpLayerPmtu.pmtuPaths tt.val }
           | _ => ({ q.paths with paths := IpLayerPmtu.pmtuPaths tt.val } : HostPaths) = q.paths) x := by
        subst ht
        cases x with
        | packetTooBig mtu' q0 => exact hpaths _
        | _ => simp only at hpaths ⊢; rw [hpaths]; exact hkp
      refine ⟨.completeReasmIcmp6 t hd.k (wire hd.unit.val) (hd.cast != .Unicast) out (.toUpperLayer pr x) [],
        { s with host := { s.host with pmtu6 := tt } },
        { q_filt with paths := { q_filt.paths with paths := IpLayerPmtu.pmtuPaths tt.val } },
        ⟨hd.r, hd.n, hd.z, hd.body, hd.code, hd.memQ, hd.kV6, hd.notAbandoned, hd.notTooLong,
          hd.finished, hd.reasmBody, hd.reasmEcn, hd.fullEq, hd.linkEq, hrecv, pos,
          { q.paths with paths := IpLayerPmtu.pmtuPaths tt.val }, q.sent6Frag,
          hacc58, hans q t q.paths _ q.sent6 q.sent6Frag hst, by simp [q_filt, hd.heldEq]⟩,
        ipInv0_with_pmtu hd.hostInv tt htab, ⟨rfl, rfl⟩, Or.inr rfl⟩
  have hrun_comp := Machines.Rfc.Runs.snoc hrun hstep_comp
  obtain ⟨hlog2, hno2⟩ := IpLayerRuns.onTime_extend hrun hrun_comp hlog' hno'
    (es := [ev_comp]) (fun e he => by simp only [List.mem_singleton] at he; subst he; exact htm_c)
  obtain ⟨ext, hown, hfrom, hfin, hlogf⟩ :=
    recoverable_of_not_overdue mem c e4 e6 g4 g6 sN _ qN hrun_comp hinvN hlog2 t hno2
  refine ⟨ev_comp :: ext, ?_, ?_, by simpa [List.append_assoc] using hfin, by simpa [List.append_assoc] using hlogf⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | h2
    · exact hown_c
    · exact hown e h2
  · intro e he t' ht'
    rcases List.mem_cons.mp he with rfl | h2
    · rcases htm_c with htn | hts
      · rw [htn] at ht'; cases ht'
      · rw [hts, Option.some.injEq] at ht'; omega
    · exact hfrom e h2 t' ht'

/-! ## Universal `IpRelCore` refinement proof -/

private theorem ip_progress_aux {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (hto_half : c.reassembly_timeout_ms.val ≤ U64.max / 2) :
    let m := Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem
    let r := Whole.whole (hostOf c e4 e6 g4 g6) ipChoices
    let Rel := IpRelCore mem c e4 e6 g4 g6
    ∃ (rank burst : Ip M A4 A6 R4 R6 Sl Re Ms Mb → Nat),
      (∀ {s l h} (now : U64) s', Rel s l h → m.pull s now = ok (.Taken, s') → rank s' < rank s) ∧
      (∀ {s l h} (now : U64) s', Rel s l h → m.pull s now = ok (.Nothing, s') → rank s' ≤ rank s) ∧
      (∀ {s l h} (now : U64) s', Rel s l h → m.LayerInst.prepare s now = ok (none, s') → rank s' ≤ rank s) ∧
      (∀ {s l h} (now : U64) s' s'' (w : U64),
        Rel s l h → m.LayerInst.prepare s now = ok (none, s') →
        m.pull s' now = ok (.Nothing, s'') →
        m.LayerInst.wake s' = ok w → w.val ≠ U64.max → r.clock l now < U64.max / 2 →
        r.clock l now < w.val ∧
          ∃ o'' s3, m.LayerInst.prepare s' w = ok (o'', s3) ∧
            (o''.isSome = true ∨ (∃ x s4, m.pull s3 w = ok (.Up x, s4)) ∨
              (∃ w'' s4, m.LayerInst.wake s3 = ok w'' ∧ w''.val = U64.max ∧
                m.pull s3 w = ok (.Nothing, s4)) ∨
              rank s3 < rank s')) ∧
      (∀ {s l h} (now : U64) hd s' out s'' out',
        Rel s l h → m.LayerInst.prepare s now = ok (some hd, s') →
        out.length = hd.len.val → m.LayerInst.emit s' now out = ok (s'', out') →
        burst s'' < burst s) ∧
      (∀ {s l h} (now : U64) hd s' f s'',
        Rel s l h → m.LayerInst.prepare s now = ok (some hd, s') →
        m.LayerInst.unsent s' now f = ok s'' →
        burst s'' < burst s) := by
  intro m r Rel
  have hmax64 : core.num.U64.MAX.val = U64.max := by
    simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  refine ⟨ipRank mem, ipBurst mem, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) `pull = .Taken`: impossible
    intro s l h now s' _ hpull; dsimp only [m] at hpull
    rw [pull_spec, Result.ok.injEq, Prod.mk.injEq] at hpull; cases hpull.1
  · -- (2a) `pull = .Nothing`
    intro s l h now s' _ hpull
    dsimp only [m] at hpull
    rw [pull_spec, Result.ok.injEq, Prod.mk.injEq] at hpull
    rw [← hpull.2]
  · -- (2b) `prepare = none` never increases `ipRank`
    intro s l h now s' hrel hprep
    dsimp only [m] at hprep
    obtain ⟨q, hrun, hinv, hinv6, _, _⟩ := hrel
    obtain ⟨o0, s1, _, ds, es, hprep0, _, _, _, _, hww_wt, _, _, _, _, _, hact, _, _, _, _, _, _, hdrop, _, _, _, _⟩ :=
      ip_prepare_spec mem c e4 e6 g4 g6 s q now hinv hinv6 (hinv.unfinished hrun)
    rw [hprep, Result.ok.injEq, Prod.mk.injEq] at hprep0
    obtain ⟨_, rfl⟩ := hprep0
    unfold ipRank; omega
  · -- (3) finite wake `w ≠ U64.max` with `r.clock l now < U64.max / 2`
    intro s l h now s' s'' w hrel hprep _ hwake hw_ne_max hclk_half
    dsimp only [m] at hprep hwake
    obtain ⟨q, hrun, hinv, hinv6, _, hnow_eq⟩ := hrel
    have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
      simp only [Machines.Rfc.clock, Machines.callTime, r, hnow_eq]
    have hclk_lt_m1 : max (min now.val (U64.max - 1)) s.host.now.val < U64.max - 1 := by
      have h64 : 2 ≤ U64.max := by simp [U64.max, U64.numBits]
      omega
    obtain ⟨o0, s1, q1, ds, es, hprep0, hinv1, hinv6_1, hww1_ne0, _, _, hww1_gt, _, hcnt1, hnow_nil, hnow_cons, _, _, _, hearl1, _, hruns1, hio1, hdrop, _, honone, _, _⟩ :=
      ip_prepare_spec mem c e4 e6 g4 g6 s q now hinv hinv6 (hinv.unfinished hrun)
    rw [hprep, Result.ok.injEq, Prod.mk.injEq] at hprep0
    obtain ⟨ho0, rfl⟩ := hprep0
    have hq1_nil : q1.owed = [] := honone ho0.symm
    have hww1_lt : r.clock l now < s'.host.want_wake.val := by
      rw [hclk]; exact hww1_gt hclk_lt_m1
    have hearl1_lt : r.clock l now < s'.reasm.earliest.val := by
      rw [hclk]; exact hearl1 hclk_lt_m1
    obtain ⟨w0, hw0_ok, _, _, hw0_min, _, _⟩ := wake_spec mem c e4 e6 g4 g6 s' q1 hinv1
    rw [hwake, Result.ok.injEq] at hw0_ok; subst hw0_ok
    have hw_gt : r.clock l now < w.val := by
      rw [hw0_min hq1_nil]; exact Nat.lt_min.mpr ⟨hww1_lt, hearl1_lt⟩
    have hs'_now_le : s'.host.now.val ≤ r.clock l now := by
      by_cases hde : ds = [] ∧ es = []
      · rw [hnow_nil hde.1 hde.2, hclk]; exact Nat.le_max_right _ _
      · rw [hnow_cons (by
          by_cases h1 : ds = []
          · exact Or.inr (fun h2 => hde ⟨h1, h2⟩)
          · exact Or.inl h1), hclk]
    have hmax_w : max (min w.val (U64.max - 1)) s'.host.now.val = w.val := by
      have h1 : w.val ≤ U64.max := by scalar_tac
      omega
    have hw_lt_max : w.val < U64.max := by
      have h1 : w.val ≤ U64.max := by scalar_tac
      omega
    have hrun1 := runs_append_list hrun hruns1
    have hlat1_le : r.latest (l ++ (ds.map (Whole.Ev.outTooBig (max (min now.val (U64.max - 1)) s.host.now.val)) ++ es)) ≤
        r.clock l now := by
      rw [latest_append]
      cases hes : ds.map (Whole.Ev.outTooBig (max (min now.val (U64.max - 1)) s.host.now.val)) ++ es with
      | nil => simp [Machines.Rfc.latest, Machines.Rfc.clock, Machines.callTime]
      | cons e0 rest =>
        rw [latest_all_some r (e0 :: rest) (max (min now.val (U64.max - 1)) s.host.now.val)
          (fun e he => (hio1 e (by rw [hes]; exact he)).2.2.2.2) (List.cons_ne_nil _ _)]
        simp only [Machines.Rfc.clock, Machines.callTime, r, hnow_eq]; omega
    have hdl_lt : ∀ kr ∈ q1.reasm, kr.2.first + timeout (hostOf c e4 e6 g4 g6) kr.1 < U64.max := by
      intro kr hkr
      have hfirst_le : kr.2.first ≤ r.latest (l ++ (ds.map (Whole.Ev.outTooBig (max (min now.val (U64.max - 1)) s.host.now.val)) ++ es)) :=
        runs_reasm_first_le_latest (hostOf c e4 e6 g4 g6) ipChoices hrun1 kr hkr
      have hto_le : timeout (hostOf c e4 e6 g4 g6) kr.1 ≤ U64.max / 2 := by
        cases kr.1 with
        | v4 _ _ _ _ =>
          simp only [timeout, hostOf, RfcFormIpReading.ipHostOf]
          have h2 : 1 ≤ U64.max / 2 := by simp [U64.max, U64.numBits]
          omega
        | v6 _ _ _ =>
          simp only [timeout]
          have h60k : 60000 ≤ U64.max / 2 := by simp [U64.max, U64.numBits]
          exact h60k
      omega
    obtain ⟨o'', s3, q3, ds, es3, hprep3, _, _, _, _, hww3_wt, _, hww3_clr, _, _, _, hact3, _, _, _, hprog3, _, _, hdrop, _, _, _, _⟩ :=
      ip_prepare_spec mem c e4 e6 g4 g6 s' q1 w hinv1 hinv6_1 (hinv1.unfinished hrun1)
    refine ⟨hw_gt, o'', s3, hprep3, Or.inr (Or.inr (Or.inr ?_))⟩
    have hs'_len0 : s'.host.icmp.len.val = 0 := by
      have := hinv1.owed.2.2.2.2.2.1; rw [hq1_nil] at this; simpa using this.symm
    by_cases hearl_le : s'.reasm.earliest.val ≤ w.val
    · have hact_lt : activeSlots mem s3 < activeSlots mem s' :=
        hprog3 (by rw [hmax_w]; exact hearl_le) (by rw [hmax_w]; exact hw_lt_max)
          hdl_lt
      unfold ipRank; omega
    · have hww_eq_w : s'.host.want_wake.val = w.val := by
        have := hw0_min hq1_nil; omega
      have hww_ne_max : s'.host.want_wake ≠ core.num.U64.MAX := by
        intro h; have := congrArg UScalar.val h; rw [hmax64] at this; omega
      have hs3_max : s3.host.want_wake = core.num.U64.MAX :=
        hww3_clr hww1_ne0 hww_ne_max (by rw [hmax_w, hww_eq_w])
      have hwt_lt : wantWeight s3.host.want_wake < wantWeight s'.host.want_wake := by
        unfold wantWeight
        have hmax_ne0 : core.num.U64.MAX ≠ 0#u64 := by decide
        simp [hs3_max, hmax_ne0, hww1_ne0, hww_ne_max]
      unfold ipRank; omega
  · -- (4a) `emit` strictly decreases `ipBurst`
    intro s l h now hd s' out s'' out' hrel hprep hout_len hemit
    dsimp only [m] at hprep hemit
    obtain ⟨q, hrun, hinv, hinv6, _, _⟩ := hrel
    obtain ⟨o0, s1, q1, ds, es, hprep0, hinv1, _, _, _, _, _, _, _, _, _, hact1, hlen1, _, _, _, _, _, hdrop, hnil1, _, hcons1, _⟩ :=
      ip_prepare_spec mem c e4 e6 g4 g6 s q now hinv hinv6 (hinv.unfinished hrun)
    rw [hprep, Result.ok.injEq, Prod.mk.injEq] at hprep0
    obtain ⟨ho0, rfl⟩ := hprep0
    cases hq1 : q1.owed with
    | nil => have := hnil1 hq1; rw [← ho0] at this; cases this
    | cons f rest =>
      obtain ⟨hd0, hsome, hlen_f, _, _, _, _, _, hfit_f⟩ := hcons1 f rest hq1
      rw [← ho0, Option.some.injEq] at hsome; subst hsome
      obtain ⟨s2, out2, q2, hemit0, _, _, _, _, hreasm2, _, howed2, _, hinv2⟩ :=
        emit_spec mem c e4 e6 g4 g6 s' q1 now 0 f rest out hinv1 hq1 (by omega) hfit_f
      rw [hemit, Result.ok.injEq, Prod.mk.injEq] at hemit0
      obtain ⟨rfl, _⟩ := hemit0
      have hact2 : activeSlots mem s'' = activeSlots mem s' := by unfold activeSlots; rw [hreasm2]
      have hlen_s' : s'.host.icmp.len.val = rest.length + 1 := by
        have := hinv1.owed.2.2.2.2.2.1; rw [hq1] at this; simpa using this.symm
      have hlen_s'' : s''.host.icmp.len.val = rest.length := by
        have := hinv2.owed.2.2.2.2.2.1; rw [howed2] at this; simpa using this.symm
      unfold ipBurst; omega
  · -- (4b) `unsent` strictly decreases `ipBurst`
    intro s l h now hd s' why s'' hrel hprep hunsent
    dsimp only [m] at hprep hunsent
    obtain ⟨q, hrun, hinv, hinv6, _, _⟩ := hrel
    obtain ⟨o0, s1, q1, ds, es, hprep0, hinv1, _, _, _, _, _, _, _, _, _, hact1, hlen1, _, _, _, _, _, hdrop, hnil1, _, hcons1, _⟩ :=
      ip_prepare_spec mem c e4 e6 g4 g6 s q now hinv hinv6 (hinv.unfinished hrun)
    rw [hprep, Result.ok.injEq, Prod.mk.injEq] at hprep0
    obtain ⟨ho0, rfl⟩ := hprep0
    cases hq1 : q1.owed with
    | nil => have := hnil1 hq1; rw [← ho0] at this; cases this
    | cons f rest =>
      obtain ⟨s2, q2, hunsent0, _, _, hreasm2, _, howed2, _, hinv2⟩ :=
        unsent_spec mem c e4 e6 g4 g6 s' q1 now why f rest hinv1 hq1
      rw [hunsent, Result.ok.injEq] at hunsent0; subst hunsent0
      have hact2 : activeSlots mem s'' = activeSlots mem s' := by unfold activeSlots; rw [hreasm2]
      have hlen_s' : s'.host.icmp.len.val = rest.length + 1 := by
        have := hinv1.owed.2.2.2.2.2.1; rw [hq1] at this; simpa using this.symm
      have hlen_s'' : s''.host.icmp.len.val = rest.length := by
        have := hinv2.owed.2.2.2.2.2.1; rw [howed2] at this; simpa using this.symm
      unfold ipBurst; omega

private theorem ip_meets_rfc_aux {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (hto_half : c.reassembly_timeout_ms.val ≤ U64.max / 2) :
    Machines.Calls.MeetsRfc
      (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem)
      ({ call := fun s now qy => do
           let x ← Ip.max_sizes4 mem s now qy
           ok (x, s)
         admits := fun _ _ => True } :
        Machines.Calls.Api (Ip M A4 A6 R4 R6 Sl Re Ms Mb) (U32 × U32 × U8) (U32 × U32))
      (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices)
      RfcFormIpReading.ipReading
      RfcFormIpReading.ipMaxPacketLen
      RfcFormIpReading.ipBack
      RfcFormIpReading.ipBackUp
      (IpRelCore mem c e4 e6 g4 g6)
      (fun rq n => n = rq.payload.val)
      (fun rd n => n = rd.bytes.val) := by
  set r := Whole.whole (hostOf c e4 e6 g4 g6) ipChoices
  set m := Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem
  have hmax64 : core.num.U64.MAX.val = U64.max := by
    simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  have howes_of_fits : ∀ {s q} (now : U64), IpInv mem c e4 e6 g4 g6 s q →
      ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm → (∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z) →
      q.owed.dropWhile (IpLayerFrontFitting.outgrown (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths) ≠ [] →
      Machines.Calls.OwesPrepare m s now := by
    intro s q now hinv hinv6 hunfq hfits
    obtain ⟨o, s1, q1, ds, es, hprep, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdrop, _, _, _, _⟩ :=
      ip_prepare_spec mem c e4 e6 g4 g6 s q now hinv hinv6 hunfq
    cases ho : o with
    | none => exact absurd (hdrop ho) hfits
    | some hd => exact ⟨hd, s1, by rw [← ho]; exact hprep⟩
  constructor
  · -- `kept`
    intro s l h ⟨_, _, _, _, hkept, _⟩
    exact hkept
  · -- `arrive`
    intro s l h now b hrel
    obtain ⟨q, hrun, hinv, hinv6, hkept, hnow_eq⟩ := hrel
    have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
      simp only [Machines.Rfc.clock, Machines.callTime, r, hnow_eq]
    have hcnt_pos : 0 < s.host.icmp.count.val := hinv.owed.1
    cases b with
    | Packet pkt =>
      cases pkt with
      | Ipv4 p link =>
        obtain ⟨a, s', harr, ha_ok, _, s1, q0, pre, hpre, hinv1, hs4x, he6x, hres⟩ :=
          v4_arrive_spec mem c e4 e6 g4 g6 s q hinv (hinv.unfinished hrun) hcnt_pos (callNow now) (r.clock l now)
            (by rw [hclk, callNow_val]) (by rw [hclk]; have := hinv.limitNow.2; omega) link p
        have harr' : m.arrive s now (.Packet (.Ipv4 p link)) = ok (a, s') := by
          show Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
            mem s now (.Packet (.Ipv4 p link)) = ok (a, s')
          unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
          rw [call_time_eq, bind_ok]; exact harr
        refine ⟨a, s', harr', by cases a <;> exact trivial, ?_⟩
        obtain ⟨hrun_pre, hio_pre, hnow1pre⟩ := pre_of_arrival4 hpre hrun
        obtain ⟨hkept_pre, hnow_pre, hclk_pre, hat_pre, hont_pre⟩ :=
          pre_facts mem c e4 e6 g4 g6 now (r.clock l now) hrun hinv hkept hnow_eq hclk hrun_pre hinv1 hio_pre hnow1pre
        have hinv6_pre : ReasmV6Inv (hostOf c e4 e6 g4 g6) q0.reasm := reasmV6Inv_of_pre4 hpre hinv6
        rcases hres with ⟨rfl, hs_eq, hp1, hfits⟩ |
          ⟨ev, q', hstep, hbel, habv, hdwn, htm, hbody⟩
        · right
          refine ⟨rfl, howes_of_fits now hinv hinv6 (hinv.unfinished hrun) hfits, hp1, pre,
            ⟨q0, hrun_pre, by rw [hs_eq]; exact hinv1, hinv6_pre, kept_offered _ hkept_pre, by rw [hs_eq]; exact hnow_pre⟩,
            hat_pre, hont_pre⟩
        · left
          rw [← hclk_pre] at htm hbody
          refine arrive_goal_of_pre m r _ _ s' a _ now l pre h hclk_pre hat_pre hont_pre ?_
          -- from here on, the state the `pre` events leave plays the part of the state before the arrival
          rename' s => s_o, l => l_o, q => q_o, hrun => hrun_o, hinv => hinv_o, hinv6 => hinv6_o,
            hkept => hkept_o, hnow_eq => hnow_eq_o, hclk => hclk_o
          generalize l_o ++ pre = l at hrun_pre hkept_pre hnow_pre hclk_pre htm hbody ⊢
          rename' s1 => s, q0 => q, hrun_pre => hrun, hinv1 => hinv, hinv6_pre => hinv6,
            hkept_pre => hkept, hnow_pre => hnow_eq
          have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
            simp only [Machines.Rfc.clock, Machines.callTime, r, hnow_eq]
          have hrun1 := Machines.Rfc.Runs.snoc hrun hstep
          have hnot6_1 : ∀ t p0 g0 pos0 fld0, ev ≠ .frag6 t p0 g0 pos0 fld0 := by
            intro t p0 g0 pos0 fld0 heq; rw [heq] at hbel; cases hbel
          have hinv6_1 := reasmV6Inv_of_step hstep hnot6_1 hinv6
          have hnow1 : s'.host.now.val = r.latest (l ++ [ev]) := by
            rw [latest_append, ← hnow_eq]
            rcases htm with ⟨htn, hnw⟩ | ⟨hts, hnw⟩
            · rw [hnw, latest_singleton_none _ _ htn]; simp
            · rw [hnw, latest_singleton_some _ _ _ hts, hclk]; omega
          rcases hbody with ⟨rfl, hup, hdone⟩ | ⟨u, u', rfl, hup, hru, htr, hinv', _, _⟩ | ⟨rfl, hnow_t, hup, ⟨hhd⟩, _, _⟩
          · rcases hdone with ⟨hinv', _, _⟩ | ⟨ev2, q2, hnow_t, hstep2, hbel2, habv2, hup2, hdwn2, htm2, hinv2, _, _⟩
            · have hkept' := kept_step (xs := .below (.Packet (.Ipv4 p link)) :: Machines.Calls.answer .Done) hrun1 hkept
                (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, hbel, ipWire_eq_wire, ipCastOf_eq])
                (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, habv])
                (by simp [Machines.Calls.ups, Machines.Calls.answer, hup])
                (by simp [Machines.Calls.downs, Machines.Calls.answer, hdwn])
              have hat_ev : r.At (r.clock l now) [ev] := fun x hx t' ht' => by
                  simp only [List.mem_singleton] at hx; subst hx
                  rcases htm with ⟨htn, _⟩ | ⟨hts, _⟩
                  · rw [htn] at ht'; cases ht'
                  · rw [hts, Option.some.injEq] at ht'; exact ht'.symm
              refine ⟨[ev], fun _ => ⟨q', hrun1, hinv', hinv6_1, hkept', hnow1⟩,
                hat_ev,
                (onTime_of_runs mem c e4 e6 g4 g6 s s' l _ q q' hrun hinv hrun1 hinv' _ hat_ev),
                (fun h => by cases h), (fun _ h => by cases h)⟩
            · have hrun2 : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
                  (l ++ [ev, ev2]) q2 := by
                rw [show l ++ [ev, ev2] = (l ++ [ev]) ++ [ev2] by simp]
                exact .snoc hrun1 hstep2
              have hnot6_2 : ∀ t p0 g0 pos0 fld0, ev2 ≠ .frag6 t p0 g0 pos0 fld0 := by
                intro t p0 g0 pos0 fld0 heq; rw [heq] at hbel2; cases hbel2
              have hinv6_2 := reasmV6Inv_of_step hstep2 hnot6_2 hinv6_1
              have hnow2 : s'.host.now.val = r.latest (l ++ [ev, ev2]) := by
                rw [show l ++ [ev, ev2] = (l ++ [ev]) ++ [ev2] by simp,
                  latest_append, ← hnow1]
                rcases htm2 with htn2 | hts2
                · rw [latest_singleton_none _ _ htn2]; simp
                · rw [latest_singleton_some _ _ _ hts2, hnow_t, Nat.max_self]
              have hkept2 := kept_step (xs := .below (.Packet (.Ipv4 p link)) :: Machines.Calls.answer .Done) hrun2 hkept
                (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, hbel, hbel2, ipWire_eq_wire, ipCastOf_eq])
                (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, habv, habv2])
                (by simp [Machines.Calls.ups, Machines.Calls.answer, hup, hup2])
                (by simp [Machines.Calls.downs, Machines.Calls.answer, hdwn, hdwn2])
              have hat_ev : r.At (r.clock l now) [ev, ev2] := fun x hx t' ht' => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl
                  · rcases htm with ⟨htn, _⟩ | ⟨hts, _⟩
                    · rw [htn] at ht'; cases ht'
                    · rw [hts, Option.some.injEq] at ht'; exact ht'.symm
                  · rcases htm2 with htn2 | hts2
                    · rw [htn2] at ht'; cases ht'
                    · rw [hts2, Option.some.injEq] at ht'; exact ht'.symm
              refine ⟨[ev, ev2], fun _ => ⟨q2, hrun2, hinv2, hinv6_2, hkept2, hnow2⟩,
                hat_ev,
                (onTime_of_runs mem c e4 e6 g4 g6 s s' l _ q q2 hrun hinv hrun2 hinv2 _ hat_ev),
                (fun h => by cases h), (fun _ h => by cases h)⟩
          · have hkept' := kept_step (xs := .below (.Packet (.Ipv4 p link)) :: Machines.Calls.answer (.Up u)) hrun1 hkept
              (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, hbel, ipWire_eq_wire, ipCastOf_eq])
              (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, habv])
              (by simp [Machines.Calls.ups, Machines.Calls.answer, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil,
                    hup, readUp4_to_reading u u' hru])
              (by simp [Machines.Calls.downs, Machines.Calls.answer, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil, hdwn])
            have hrel_core' : IpRelCore mem c e4 e6 g4 g6 s' (l ++ [ev])
                (h ++ .below (.Packet (.Ipv4 p link)) :: Machines.Calls.answer (.Up u)) :=
              ⟨q', hrun1, hinv', hinv6_1, hkept', hnow1⟩
            have hupward : ∃ up, u = .Upward up := by
              cases hu_eq : u with
              | Upward up => exact ⟨up, rfl⟩
              | ProbeDue _ _ => rw [hu_eq] at hru; cases hru
            have herr_now : ∀ pr er, u = .Upward (.Error pr er) → min now.val (U64.max - 1) ≤ s'.host.now.val := by
              intro pr er hu_eq
              rw [hu_eq] at hru
              cases u' with
              | upward up' =>
                cases up' with
                | error pr' er' =>
                  rcases htm with ⟨htn, _⟩ | ⟨_, hnw⟩
                  · exfalso
                    cases ev with
                    | recv4 _ _ out0 =>
                      simp only [Whole.whole, Machines.Rfc.ofSteps] at hup
                      cases out0 with
                      | none | transport _ _ => cases hup
                      | error _ _ => exact hstep.1.elim
                    | icmp4 _ _ _ _ _ _ | frag4 _ _ _ => cases htn
                    | _ => cases hbel
                  · rw [hnw, hclk]; exact Nat.le_max_left _ _
                | _ => cases hru
              | _ => cases hru
            have hat_ev : r.At (r.clock l now) [ev] := fun x hx t' ht' => by
                simp only [List.mem_singleton] at hx; subst hx
                rcases htm with ⟨htn, _⟩ | ⟨hts, _⟩
                · rw [htn] at ht'; cases ht'
                · rw [hts, Option.some.injEq] at ht'; exact ht'.symm
            refine ⟨[ev], fun _ => hrel_core',
              hat_ev,
              (onTime_of_runs mem c e4 e6 g4 g6 s s' l _ q q' hrun hinv hrun1 hinv' _ hat_ev),
              (fun h => by cases h), ?_⟩
            intro x hx why hbu
            injection hx with hx; subst hx
            exact ip_refused_v4 mem c e4 e6 g4 g6 now u hrel_core' htr herr_now hupward why hbu
          · have hkept' := kept_step (xs := [.below (.Packet (.Ipv4 p link))]) hrun1 hkept
              (by simp [Machines.Calls.tookBelow, RfcFormIpReading.ipReading, hbel, ipWire_eq_wire, ipCastOf_eq])
              (by simp [Machines.Calls.tookAbove, habv])
              (by simp [Machines.Calls.ups, hup])
              (by simp [Machines.Calls.downs, hdwn])
            have hat_ev : r.At (r.clock l now) [ev] := fun x hx t' ht' => by
                simp only [List.mem_singleton] at hx; subst hx
                rcases htm with ⟨htn, _⟩ | ⟨hts, _⟩
                · rw [htn] at ht'; cases ht'
                · rw [hts, Option.some.injEq] at ht'; exact ht'.symm
            refine ⟨[ev], (fun h => absurd rfl h),
              hat_ev,
              (held_v4_onTime mem c e4 e6 g4 g6 hrun (fun k r hm _ => hinv.sound k r hm) hrun1 hhd _ hat_ev),
              (fun _ => heldThen_v4 mem c e4 e6 g4 g6 now hrun1 hinv6_1 hkept' hnow1
                (by rw [hnow_t, hclk]; exact Nat.le_max_left _ _) hhd),
              (fun _ h => by cases h)⟩
      | Ipv6 p mc =>
        let lc : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
        have hcast6 : cast6 mc = ok lc := by unfold cast6; dsimp only [lc]; cases mc <;> rfl
        have hlc_ne : (lc != .Unicast) = mc := by dsimp only [lc]; cases mc <;> simp [bne]
        have hr6z : (s.host.routes6_len != 0#usize) = false := by rw [hinv.defaults.2.2]; decide
        obtain ⟨a, s', harr6, ha_ok, hres⟩ :=
          v6_arrive_spec mem c e4 e6 g4 g6 s q hinv hinv6 (hinv.unfinished hrun) hcnt_pos (callNow now) (r.clock l now)
            (by rw [hclk, callNow_val]) (by rw [hclk]; have := hinv.limitNow.2; omega) lc p
        have harr : m.arrive s now (.Packet (.Ipv6 p mc)) = ok (a, s') := by
          show Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
            mem s now (.Packet (.Ipv6 p mc)) = ok (a, s')
          unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
          simp only [call_time_eq, hr6z, Bool.false_eq_true, ↓reduceIte, bind_ok, hcast6, harr6]
        refine ⟨a, s', harr, by cases a <;> exact trivial, ?_⟩
        rcases hres with ⟨rfl, rfl, hfits, hctrl6⟩ |
          ⟨s1, q0, pre, hpre, hinv1, hinv6_pre, hs4x, ev, q', hstep, hbel, habv, hdwn, htm, hbody⟩
        · right
          refine ⟨rfl, howes_of_fits now hinv hinv6 (hinv.unfinished hrun) hfits, hctrl6, [],
            ⟨q, by simpa using hrun, hinv, hinv6, by simpa using kept_offered _ hkept, by simpa using hnow_eq⟩,
            (fun _ h => by cases h),
            fun hrec => by simpa using hrec⟩
        · left
          have heff_t : (if callNow now > s.host.now then callNow now else s.host.now).val = r.clock l now := by
            rw [hclk]; exact ipEff_val now s.host.now
          obtain ⟨hrun_pre, hio_pre, hnow1pre⟩ := pre_of_arrival6 hpre heff_t hrun
          obtain ⟨hkept_pre, hnow_pre, hclk_pre, hat_pre, hont_pre⟩ :=
            pre_facts mem c e4 e6 g4 g6 now (r.clock l now) hrun hinv hkept hnow_eq hclk hrun_pre hinv1 hio_pre hnow1pre
          rw [← hclk_pre] at htm hbody
          refine arrive_goal_of_pre m r _ _ s' a _ now l pre h hclk_pre hat_pre hont_pre ?_
          -- from here on, the state the `pre` events leave plays the part of the state before the arrival
          rename' s => s_o, l => l_o, q => q_o, hrun => hrun_o, hinv => hinv_o, hinv6 => hinv6_o,
            hkept => hkept_o, hnow_eq => hnow_eq_o, hclk => hclk_o
          generalize l_o ++ pre = l at hrun_pre hkept_pre hnow_pre hclk_pre htm hbody ⊢
          rename' s1 => s, q0 => q, hrun_pre => hrun, hinv1 => hinv, hinv6_pre => hinv6,
            hkept_pre => hkept, hnow_pre => hnow_eq
          have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
            simp only [Machines.Rfc.clock, Machines.callTime, r, hnow_eq]
          rw [hlc_ne] at hbel
          have hrun1 := Machines.Rfc.Runs.snoc hrun hstep
          have hnow1 : s'.host.now.val = r.latest (l ++ [ev]) := by
            rw [latest_append, ← hnow_eq]
            rcases htm with ⟨htn, hnw⟩ | ⟨hts, hnw⟩
            · rw [hnw, latest_singleton_none _ _ htn]; simp
            · rw [hnw, latest_singleton_some _ _ _ hts, hclk]; omega
          rcases hbody with ⟨rfl, hup, hdone⟩ | ⟨u, u', rfl, hup, hru, htr, hinv', hinv6', _⟩ | ⟨rfl, hnow_t, hup, ⟨hhd⟩, _⟩
          · rcases hdone with ⟨hinv', hinv6', _⟩ | ⟨ev2, q2, hnow_t, hstep2, hbel2, habv2, hup2, hdwn2, htm2, hinv2, hinv6_2, _⟩
            · have hkept' := kept_step (xs := .below (.Packet (.Ipv6 p mc)) :: Machines.Calls.answer .Done) hrun1 hkept
                (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, hbel, ipWire_eq_wire])
                (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, habv])
                (by simp [Machines.Calls.ups, Machines.Calls.answer, hup])
                (by simp [Machines.Calls.downs, Machines.Calls.answer, hdwn])
              have hat_ev : r.At (r.clock l now) [ev] := fun x hx t' ht' => by
                  simp only [List.mem_singleton] at hx; subst hx
                  rcases htm with ⟨htn, _⟩ | ⟨hts, _⟩
                  · rw [htn] at ht'; cases ht'
                  · rw [hts, Option.some.injEq] at ht'; exact ht'.symm
              refine ⟨[ev], fun _ => ⟨q', hrun1, hinv', hinv6', hkept', hnow1⟩,
                hat_ev,
                (onTime_of_runs mem c e4 e6 g4 g6 s s' l _ q q' hrun hinv hrun1 hinv' _ hat_ev),
                (fun h => by cases h), (fun _ h => by cases h)⟩
            · have hrun2 : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
                  (l ++ [ev, ev2]) q2 := by
                rw [show l ++ [ev, ev2] = (l ++ [ev]) ++ [ev2] by simp]
                exact .snoc hrun1 hstep2
              have hnow2 : s'.host.now.val = r.latest (l ++ [ev, ev2]) := by
                rw [show l ++ [ev, ev2] = (l ++ [ev]) ++ [ev2] by simp,
                  latest_append, ← hnow1]
                rcases htm2 with htn2 | hts2
                · rw [latest_singleton_none _ _ htn2]; simp
                · rw [latest_singleton_some _ _ _ hts2, hnow_t, Nat.max_self]
              have hkept2 := kept_step (xs := .below (.Packet (.Ipv6 p mc)) :: Machines.Calls.answer .Done) hrun2 hkept
                (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, hbel, hbel2, ipWire_eq_wire])
                (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, habv, habv2])
                (by simp [Machines.Calls.ups, Machines.Calls.answer, hup, hup2])
                (by simp [Machines.Calls.downs, Machines.Calls.answer, hdwn, hdwn2])
              have hat_ev : r.At (r.clock l now) [ev, ev2] := fun x hx t' ht' => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl
                  · rcases htm with ⟨htn, _⟩ | ⟨hts, _⟩
                    · rw [htn] at ht'; cases ht'
                    · rw [hts, Option.some.injEq] at ht'; exact ht'.symm
                  · rcases htm2 with htn2 | hts2
                    · rw [htn2] at ht'; cases ht'
                    · rw [hts2, Option.some.injEq] at ht'; exact ht'.symm
              refine ⟨[ev, ev2], fun _ => ⟨q2, hrun2, hinv2, hinv6_2, hkept2, hnow2⟩,
                hat_ev,
                (onTime_of_runs mem c e4 e6 g4 g6 s s' l _ q q2 hrun hinv hrun2 hinv2 _ hat_ev),
                (fun h => by cases h), (fun _ h => by cases h)⟩
          · have hkept' := kept_step (xs := .below (.Packet (.Ipv6 p mc)) :: Machines.Calls.answer (.Up u)) hrun1 hkept
              (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, hbel, ipWire_eq_wire])
              (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, habv])
              (by simp [Machines.Calls.ups, Machines.Calls.answer, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil,
                    hup, readUp6_to_reading u u' hru])
              (by simp [Machines.Calls.downs, Machines.Calls.answer, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil, hdwn])
            have hrel_core' : IpRelCore mem c e4 e6 g4 g6 s' (l ++ [ev])
                (h ++ .below (.Packet (.Ipv6 p mc)) :: Machines.Calls.answer (.Up u)) :=
              ⟨q', hrun1, hinv', hinv6', hkept', hnow1⟩
            have hupward : ∃ up, u = .Upward up := by
              cases hu_eq : u with
              | Upward up => exact ⟨up, rfl⟩
              | ProbeDue _ _ => rw [hu_eq] at hru; cases hru
            have herr_now : ∀ pr er, u = .Upward (.Error pr er) → min now.val (U64.max - 1) ≤ s'.host.now.val := by
              intro pr er hu_eq
              rw [hu_eq] at hru
              cases u' with
              | upward up' =>
                cases up' with
                | error pr' er' =>
                  rcases htm with ⟨htn, _⟩ | ⟨_, hnw⟩
                  · exfalso
                    cases ev with
                    | recv6 _ _ out0 =>
                      simp only [Whole.whole, Machines.Rfc.ofSteps] at hup
                      cases out0 with
                      | none | transport _ _ => cases hup
                      | error _ _ =>
                        rcases hstep.1 with ⟨hrec, _⟩ | ⟨_, hc, _⟩
                        · exact hrec
                        · cases hc
                    | icmp6 _ _ _ _ _ _ | frag6 _ _ _ _ _ | reject6 _ _ _ _ _ => cases htn
                    | _ => cases hbel
                  · rw [hnw, hclk]; exact Nat.le_max_left _ _
                | _ => cases hru
              | _ => cases hru
            have hat_ev : r.At (r.clock l now) [ev] := fun x hx t' ht' => by
                simp only [List.mem_singleton] at hx; subst hx
                rcases htm with ⟨htn, _⟩ | ⟨hts, _⟩
                · rw [htn] at ht'; cases ht'
                · rw [hts, Option.some.injEq] at ht'; exact ht'.symm
            refine ⟨[ev], fun _ => hrel_core',
              hat_ev,
              (onTime_of_runs mem c e4 e6 g4 g6 s s' l _ q q' hrun hinv hrun1 hinv' _ hat_ev),
              (fun h => by cases h), ?_⟩
            intro x hx why hbu
            injection hx with hx; subst hx
            exact ip_refused_v6 mem c e4 e6 g4 g6 now u hrel_core' htr herr_now hupward why hbu
          · have hkept' := kept_step (xs := [.below (.Packet (.Ipv6 p mc))]) hrun1 hkept
              (by simp [Machines.Calls.tookBelow, RfcFormIpReading.ipReading, hbel, ipWire_eq_wire])
              (by simp [Machines.Calls.tookAbove, habv])
              (by simp [Machines.Calls.ups, hup])
              (by simp [Machines.Calls.downs, hdwn])
            have hat_ev : r.At (r.clock l now) [ev] := fun x hx t' ht' => by
                simp only [List.mem_singleton] at hx; subst hx
                rcases htm with ⟨htn, _⟩ | ⟨hts, _⟩
                · rw [htn] at ht'; cases ht'
                · rw [hts, Option.some.injEq] at ht'; exact ht'.symm
            refine ⟨[ev], (fun h => absurd rfl h),
              hat_ev,
              (held_v6_onTime mem c e4 e6 g4 g6 hrun (fun k r hm _ => hinv.sound k r hm) hrun1 hhd _ hnow_t.symm hat_ev),
              (fun _ => heldThen_v6 mem c e4 e6 g4 g6 now hrun1 hkept' hnow1
                (by rw [hnow_t, hclk]; exact Nat.le_max_left _ _) hhd),
              (fun _ h => by cases h)⟩
      | Failure f =>
        let f' : StackBoundary.LinkFailure :=
          { ipv6 := match f.destination with | .V6 _ => true | .V4 _ => false
            source := RfcFormIpReading.ipAddrOf f.source
            destination := RfcFormIpReading.ipAddrOf f.destination
            tos := f.tos.val
            nextHop := RfcFormIpReading.ipAddrOf f.next_hop }
        have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.linkFailure f') q :=
          ⟨q.paths, Or.inl rfl, rfl⟩
        have hrun' := Machines.Rfc.Runs.snoc hrun hstep
        have hkept' := kept_step (xs := .below (.Packet (.Failure f)) :: Machines.Calls.answer .Done) hrun' hkept
          (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps, f']; rfl)
          (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.ups, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.downs, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
        refine ⟨.Done, s, (by
          show Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive mem s now (.Packet (.Failure f)) = ok (.Done, s)
          unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
          rw [call_time_eq, bind_ok]), trivial, Or.inl ⟨[.linkFailure f'],
          fun _ => ⟨q, hrun', hinv, hinv6, hkept', ?_⟩,
          (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht'),
          (onTime_of_runs mem c e4 e6 g4 g6 s s l _ q q hrun hinv hrun' hinv _
              (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht')),
          (fun h => by cases h), (fun _ h => by cases h)⟩⟩
        rw [latest_append, latest_singleton_none _ _ rfl, ← hnow_eq]; simp
    | Unreachable u_ =>
      obtain ⟨s', hunr, hnow', hinv'⟩ :=
        IpLayerDropTo.unreachable_spec mem c e4 e6 g4 g6 s q hinv u_.next_hop
      have hfil : q.owed.filter (IpLayerDropTo.Keep u_.next_hop) =
          q.owed.filter (fun f => decide (f.nextHop ≠ RfcFormIpReading.ipAddrOf u_.next_hop)) := by
        rw [ipAddrOf_eq]; rfl
      have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
          (.linkUnreachable (RfcFormIpReading.ipAddrOf u_.next_hop))
          { q with owed := q.owed.filter (IpLayerDropTo.Keep u_.next_hop) } := by
        show _ = _
        exact congrArg (fun o => ({ q with owed := o } : Whole.State)) hfil
      have hrun' := Machines.Rfc.Runs.snoc hrun hstep
      have harr : m.arrive s now (.Unreachable u_) = ok (.Done, s') := by
        show Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive mem s now (.Unreachable u_) = ok (.Done, s')
        unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
        rw [call_time_eq, bind_ok]
        change (do
          let s1 ← Ip.unreachable mem s u_.next_hop
          ok (fictionet_core.layer.Arrival.Done, s1)) = _
        rw [hunr, bind_tc_ok]
      refine ⟨.Done, s', harr, trivial, Or.inl ⟨[.linkUnreachable (RfcFormIpReading.ipAddrOf u_.next_hop)],
        fun _ => ⟨_, hrun', hinv', hinv6, ?_, ?_⟩,
        (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht'),
        (onTime_of_runs mem c e4 e6 g4 g6 s s' l _ q _ hrun hinv hrun' hinv' _
            (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht')),
        (fun h => by cases h), (fun _ h => by cases h)⟩⟩
      · exact kept_step hrun' hkept
          (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.ups, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.downs, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
      · rw [hnow', latest_append, latest_singleton_none _ _ rfl, ← hnow_eq]; simp
    | Parameters p_ =>
      obtain ⟨host, q', native, hnow', hstep, hinv'⟩ :=
        link_parameters_inv mem c e4 e6 g4 g6 s q hinv p_
      let s' := { s with host := host }
      let ev : Whole.Ev := .linkMtu (RfcFormIpReading.ipLinkParametersOf p_)
      have hrun' := Machines.Rfc.Runs.snoc hrun hstep
      have hqr := (IpLayerRuns.step_frame hstep (fun h => h)).1
      have hinv6' : ReasmV6Inv (hostOf c e4 e6 g4 g6) q'.reasm := by
        rw [hqr]
        exact hinv6
      have arrival : m.arrive s now (.Parameters p_) = ok (.Done, s') := by
        show Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive mem s now (.Parameters p_) = ok (.Done, s')
        unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
        rw [call_time_eq, bind_ok]
        change (do
          let updated ← Host.link_parameters mem s.host p_
          ok (fictionet_core.layer.Arrival.Done, { s with host := updated })) = _
        rw [native, bind_tc_ok]
      refine ⟨.Done, s', arrival, trivial, Or.inl ⟨[ev],
        fun _ => ⟨q', hrun', hinv', hinv6', ?_, ?_⟩,
        (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht'),
        (onTime_of_runs mem c e4 e6 g4 g6 s s' l _ q q' hrun hinv hrun' hinv' _
          (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht')),
        (fun h => by cases h), (fun _ h => by cases h)⟩⟩
      · exact kept_step hrun' hkept
          (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps, ev])
          (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps, ev])
          (by simp [Machines.Calls.ups, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps, ev])
          (by simp [Machines.Calls.downs, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps, ev])
      · change host.now.val = _
        rw [hnow', latest_append, latest_singleton_none _ _ rfl, ← hnow_eq]
        simp
    | Address r_ =>
      let f' : StackBoundary.LinkFailure :=
        { ipv6 := false, source := [], destination := [], tos := 0, nextHop := [] }
      have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.linkFailure f') q :=
        ⟨q.paths, Or.inl rfl, rfl⟩
      have hrun' := Machines.Rfc.Runs.snoc hrun hstep
      refine ⟨.Done, s, (by
        show Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive mem s now (.Address r_) = ok (.Done, s)
        unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
        rw [call_time_eq, bind_ok]), trivial, Or.inl ⟨[.linkFailure f'],
        fun _ => ⟨q, hrun', hinv, hinv6, ?_, ?_⟩,
        (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht'),
        (onTime_of_runs mem c e4 e6 g4 g6 s s l _ q q hrun hinv hrun' hinv _
            (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht')),
        (fun h => by cases h), (fun _ h => by cases h)⟩⟩
      · exact kept_step hrun' hkept
          (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps, f'])
          (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.ups, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.downs, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
      · rw [latest_append, latest_singleton_none _ _ rfl, ← hnow_eq]; simp
  · -- `call` (`Ip.max_sizes4`)
    intro s l h now qy _ hrel
    obtain ⟨q, hrun, hinv, hinv6, hkept, hnow_eq⟩ := hrel
    obtain ⟨ans, hans_ok, hstep⟩ := max_sizes4_spec mem c e4 e6 g4 g6 s q now qy hinv
    let ev : Whole.Ev := .maxSizes ⟨false, natBytes 4 qy.1.val, natBytes 4 qy.2.1.val, qy.2.2.val⟩ ans.1.val ans.2.val
    have hrun' := Machines.Rfc.Runs.snoc hrun hstep
    have hkept' := kept_step (xs := [.above (.call qy), .up (.answer ans)]) hrun' hkept
      (by simp [Machines.Calls.tookBelow, ev, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, ev, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil,
            RfcFormIpReading.ipReading, ev, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil,
            ev, Whole.whole, Machines.Rfc.ofSteps])
    refine ⟨ans, s, [ev], by simp [hans_ok],
      ⟨q, hrun', hinv, hinv6, hkept', ?_⟩,
      (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht'),
      onTime_of_runs mem c e4 e6 g4 g6 s s l _ q q hrun hinv hrun' hinv _
          (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht')⟩
    rw [latest_append, latest_singleton_none _ _ rfl, ← hnow_eq]; simp
  · -- `pull`
    intro s l h now hrel
    obtain ⟨q, hrun, hinv, hinv6, hkept, hnow_eq⟩ := hrel
    refine ⟨.Nothing, s, [], pull_spec mem s now,
      by simp only [List.append_nil, Machines.Calls.pulled]; exact ⟨q, hrun, hinv, hinv6, hkept, hnow_eq⟩,
      (fun _ h => by cases h),
      fun hrec => by simpa using hrec,
      fun _ h => by cases h⟩
  · -- `header`
    intro s l h rq hrel
    obtain ⟨q, hrun, hinv, hinv6, hkept, hnow_eq⟩ := hrel
    obtain ⟨o, ho_ok, hnow_case, hlater_case, hnever_case⟩ := header_spec mem c e4 e6 g4 g6 s q rq hinv
    refine ⟨o, ho_ok, ?_, ?_, ?_⟩
    · intro hd ho_eq
      obtain ⟨hlen_mtu, hleast0, hbytes_eq, hwrap_spec, hunsent_spec⟩ := hnow_case hd ho_eq
      have hmtu_le : c.mtu.val ≤ 65535 := hinv.cfgOk.2.1
      refine ⟨by simp only [RfcFormIpReading.ipMaxPacketLen]; omega, by omega, ?_, ?_⟩
      · intro now out hle_out hsized
        have hout_eq : out.length = hd.len.val + rq.payload.val := by omega
        have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
          simp only [Machines.Rfc.clock, Machines.callTime, r, hnow_eq]
        obtain ⟨s', out', e, q', hwrap_ok, hout'_len, hdrop', hstep, hbel, habv, hup, hdwn, htm,
          hnow', _, _, hqr', hinv'⟩ := hwrap_spec now (r.clock l now) out hout_eq
        have hrun' := Machines.Rfc.Runs.snoc hrun hstep
        have hpad_eq : Machines.Calls.pad hd.least.val out'.val = out'.val :=
          Machines.Calls.pad_of_le (by rw [hleast0]; exact Nat.zero_le _)
        have hkept' := kept_step (xs := [.above (.unit rq (out.val.drop hd.len.val)),
            .down (.unit hd.requested (Machines.Calls.pad hd.least.val out'.val))]) hrun' hkept
          (by simp [Machines.Calls.tookBelow, hbel])
          (by simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, habv, ipSendOf_eq, ipWire_eq_wire])
          (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, hup])
          (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil,
                RfcFormIpReading.ipReading, hdwn, hpad_eq, ipAddrOf_eq, ipWire_eq_wire])
        have hnow_fin : s'.host.now.val = r.latest (l ++ [e]) := by
          rw [latest_append, latest_singleton_some _ _ _ htm, ← hnow_eq, hnow', hclk]
          omega
        have hat_ev : r.At (r.clock l now) [e] := by
          intro x hx t' ht'
          simp only [List.mem_singleton] at hx; subst hx
          rw [htm, Option.some.injEq] at ht'; exact ht'.symm
        refine ⟨s', out', [e], hwrap_ok, hout'_len, hdrop',
          by show (Machines.Calls.pad hd.least.val out'.val).length = hd.requested.bytes.val
             rw [hpad_eq]; show out'.length = hd.requested.bytes.val; rw [hout'_len, hout_eq, hbytes_eq],
          ⟨q', hrun', hinv', by rw [hqr']; exact hinv6, hkept', hnow_fin⟩,
          hat_ev,
          onTime_of_runs mem c e4 e6 g4 g6 s s' l _ q q' hrun hinv hrun' hinv' _ hat_ev⟩
      · intro now f
        obtain ⟨e, hstep, hbel, habv, hup, hdwn, htm⟩ := hunsent_spec (r.clock l now) f
        have hrun' := Machines.Rfc.Runs.snoc hrun hstep
        have hkept' := kept_step (xs := [.above (.request rq), .down (.request hd.requested),
            .unsent f, .up (.never f)]) hrun' hkept
          (by simp [Machines.Calls.tookBelow, RfcFormIpReading.ipReading, hbel, ipSendRefusalOf_eq])
          (by simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, habv, ipSendOf_eq])
          (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil,
                RfcFormIpReading.ipReading, hup, ipSendRefusalOf_eq])
          (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil,
                RfcFormIpReading.ipReading, hdwn, ipAddrOf_eq])
        refine ⟨[e], ⟨q, hrun', hinv, hinv6, hkept', ?_⟩,
          (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; rw [htm] at ht'; cases ht'),
          onTime_of_runs mem c e4 e6 g4 g6 s s l _ q q hrun hinv hrun' hinv _
              (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; rw [htm] at ht'; cases ht')⟩
        rw [latest_append, latest_singleton_none _ _ htm, ← hnow_eq]; simp
    · intro ho_eq now s' hwant _
      dsimp only [m] at hwant
      obtain ⟨hww_arm, w0, hwake0, hw0_ne⟩ := hlater_case ho_eq now s' hwant
      obtain ⟨s'_w, hwant_w, hs'_now, _, _, hinv_s'⟩ := want_spec mem c e4 e6 g4 g6 s q now rq hinv
      rw [hwant, Result.ok.injEq] at hwant_w; subst hwant_w
      refine ⟨Or.inl ⟨w0, hwake0, hw0_ne⟩, ?_⟩
      intro s'' hprep_none
      dsimp only [m] at hprep_none
      obtain ⟨o_p, s1_p, q1_p, ds, _, hprep_p, hinv1_p, _, _, hww1_arm, _, _, _, _, _, _, _, _, _, _, _, _, _, hdrop, _, honone_p, _, _⟩ :=
        ip_prepare_spec mem c e4 e6 g4 g6 s' q now hinv_s' hinv6 (hinv_s'.unfinished hrun)
      rw [hprep_none, Result.ok.injEq, Prod.mk.injEq] at hprep_p
      obtain ⟨ho_none, rfl⟩ := hprep_p
      have hq1_nil : q1_p.owed = [] := honone_p ho_none.symm
      have hww_ne_max : s''.host.want_wake ≠ core.num.U64.MAX :=
        hww1_arm (by rw [hs'_now]; exact hww_arm)
      obtain ⟨w, hw_ok, _, _, hw_min, _, _⟩ := wake_spec mem c e4 e6 g4 g6 s'' q1_p hinv1_p
      refine ⟨w, hw_ok, ?_⟩
      intro hw_max
      have hle : w.val ≤ s''.host.want_wake.val := by rw [hw_min hq1_nil]; exact Nat.min_le_left _ _
      have hww_le : s''.host.want_wake.val ≤ U64.max := by scalar_tac
      exact hww_ne_max (UScalar.eq_of_val_eq (by rw [hmax64]; omega))
    · intro f ho_eq now
      obtain ⟨e, hstep, hbel, habv, hup, hdwn, htm⟩ := hnever_case f ho_eq (r.clock l now)
      have hrun' := Machines.Rfc.Runs.snoc hrun hstep
      have hkept' := kept_step (xs := [.above (.request rq), .up (.never f)]) hrun' hkept
        (by simp [Machines.Calls.tookBelow, hbel])
        (by simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, habv, ipSendOf_eq])
        (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil,
              RfcFormIpReading.ipReading, hup, ipSendRefusalOf_eq])
        (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil, hdwn])
      refine ⟨[e], ⟨q, hrun', hinv, hinv6, hkept', ?_⟩,
        (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; rw [htm] at ht'; cases ht'),
        onTime_of_runs mem c e4 e6 g4 g6 s s l _ q q hrun hinv hrun' hinv _
            (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; rw [htm] at ht'; cases ht')⟩
      rw [latest_append, latest_singleton_none _ _ htm, ← hnow_eq]; simp
  · -- `want`
    intro s l h now rq hrel
    obtain ⟨q, hrun, hinv, hinv6, hkept, hnow_eq⟩ := hrel
    obtain ⟨s', hwant_ok, hnow', _, _, hinv'⟩ := want_spec mem c e4 e6 g4 g6 s q now rq hinv
    refine ⟨s', [], hwant_ok,
      ⟨q, by simpa using hrun, hinv', hinv6, by simpa using hkept, by rw [hnow']; simpa using hnow_eq⟩,
      (fun _ h => by cases h),
      fun hrec => by simpa using hrec⟩
  · -- `prepare`
    intro s l h now hrel
    obtain ⟨q, hrun, hinv, hinv6, hkept, hnow_eq⟩ := hrel
    have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
      simp only [Machines.Rfc.clock, Machines.callTime, r, hnow_eq]
    obtain ⟨o, s1, q1, ds, es, hprep_ok, hinv1, hinv6_1, _, _, _, _, _, _, hnow_nil, hnow_cons, _, _, _, _, _, hruns1, hio1, hdrop, hnil, honone, hcons, hndue1⟩ :=
      ip_prepare_spec mem c e4 e6 g4 g6 s q now hinv hinv6 (hinv.unfinished hrun)
    set E := ds.map (Whole.Ev.outTooBig (max (min now.val (U64.max - 1)) s.host.now.val)) ++ es with hE
    have hrun1 := runs_append_list hrun hruns1
    have hkept1 := kept_step (xs := []) hrun1 hkept
      (by simp [Machines.Calls.tookBelow, List.flatMap_eq_nil_iff.mpr (fun e he => (hio1 e he).1)])
      (by simp [Machines.Calls.tookAbove, List.flatMap_eq_nil_iff.mpr (fun e he => (hio1 e he).2.1)])
      (by simp [Machines.Calls.ups, List.flatMap_eq_nil_iff.mpr (fun e he => (hio1 e he).2.2.1)])
      (by simp [Machines.Calls.downs, List.flatMap_eq_nil_iff.mpr (fun e he => (hio1 e he).2.2.2.1)])
    have hnow1 : s1.host.now.val = r.latest (l ++ E) := by
      rw [latest_append, ← hnow_eq]
      cases hes : E with
      | nil =>
        have hde : ds = [] ∧ es = [] := by simpa [E] using hes
        rw [hnow_nil hde.1 hde.2]; simp [Machines.Rfc.latest]
      | cons e0 rest =>
        have hde : ds ≠ [] ∨ es ≠ [] := by
          by_cases h1 : ds = []
          · right; intro h2; rw [hE, h1, h2] at hes; simp at hes
          · exact Or.inl h1
        rw [hnow_cons hde,
          latest_all_some r (e0 :: rest) (max (min now.val (U64.max - 1)) s.host.now.val)
            (fun e he => (hio1 e (by rw [hes]; exact he)).2.2.2.2) (List.cons_ne_nil _ _)]
        omega
    have hrel1 : IpRelCore mem c e4 e6 g4 g6 s1 (l ++ E) h :=
      ⟨q1, hrun1, hinv1, hinv6_1, by simpa using hkept1, hnow1⟩
    have hat1 : r.At (r.clock l now) E :=
      fun e he t' ht' => by rw [(hio1 e he).2.2.2.2, Option.some.injEq] at ht'; rw [← ht', hclk]
    refine ⟨o, s1, E, hprep_ok, hrel1, hat1, ?_, ?_⟩
    · intro hd ho_eq
      cases hq1 : q1.owed with
      | nil =>
        have hnone := hnil hq1
        rw [ho_eq] at hnone; cases hnone
      | cons f rest =>
        obtain ⟨hd0, hsome, hlen_f, hlen_mtu, hnh_f, hby_f, htos_f, _, hfit_f⟩ := hcons f rest hq1
        rw [ho_eq, Option.some.injEq] at hsome; subst hsome
        have hmtu_le : c.mtu.val ≤ 65535 := hinv1.cfgOk.2.1
        refine ⟨by simp only [RfcFormIpReading.ipMaxPacketLen]; omega, by show hd.len.val = hd.requested.bytes.val; omega,
          onTime_of_runs mem c e4 e6 g4 g6 s s1 l E q q1 hrun hinv hrun1 hinv1 _ hat1,
          ?_, ?_, ?_⟩
        · -- `emit`
          intro out hout_len
          set t2 := r.clock (l ++ E) now
          have ht2 : t2 = max (min now.val (U64.max - 1)) s1.host.now.val := by
            simp only [t2, Machines.Rfc.clock, Machines.callTime, r, ← hnow1]
          obtain ⟨s2, out', q2, hemit_ok, hout'_len, hout'_w, hnow2, _, _, hqr2, _, hstep2, hinv2⟩ :=
            emit_spec mem c e4 e6 g4 g6 s1 q1 now t2 f rest out hinv1 hq1 (by omega) hfit_f
          have hrun2 := Machines.Rfc.Runs.snoc hrun1 hstep2
          have hkept2 := kept_step (xs := [.down (.unit hd.requested out'.val)]) hrun2 (by simpa using hkept1)
            (by simp [Machines.Calls.tookBelow, Whole.whole, Machines.Rfc.ofSteps])
            (by simp [Machines.Calls.tookAbove, Whole.whole, Machines.Rfc.ofSteps])
            (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, Whole.whole, Machines.Rfc.ofSteps])
            (by
              simp only [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil,
                List.flatMap_singleton, Whole.whole, Machines.Rfc.ofSteps, List.forall₂_cons,
                RfcFormIpReading.ipReading, ipAddrOf_eq, ipWire_eq_wire, hnh_f, hout'_w, htos_f]
              exact ⟨by cases f; trivial, List.Forall₂.nil⟩)
          have hat_ev : r.At t2 [.out t2 f] := by
            intro x hx t' ht'
            simp only [List.mem_singleton] at hx; subst hx
            simp only [r, Whole.whole, Machines.Rfc.ofSteps, Option.some.injEq] at ht'; exact ht'.symm
          refine ⟨s2, out', [.out t2 f], hemit_ok, by omega,
            ⟨q2, hrun2, hinv2, by rw [hqr2]; exact hinv6_1, hkept2, ?_⟩,
            hat_ev,
            onTime_of_runs mem c e4 e6 g4 g6 s1 s2 (l ++ E) _ q1 q2 hrun1 hinv1 hrun2 hinv2 _ hat_ev⟩
          · rw [latest_append, latest_singleton_some _ _ t2 rfl, ← hnow1, hnow2, ht2]; omega
        · -- `unsent`
          intro why
          obtain ⟨s2, q2, hunsent_ok, hnow2, _, _, hqr2, _, hstep2, hinv2⟩ :=
            unsent_spec mem c e4 e6 g4 g6 s1 q1 now why f rest hinv1 hq1
          have hrun2 := Machines.Rfc.Runs.snoc hrun1 hstep2
          have hkept2 := kept_step (xs := [.down (.request hd.requested), .unsent why]) hrun2 (by simpa using hkept1)
            (by simp [Machines.Calls.tookBelow, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps, ipSendRefusalOf_eq])
            (by simp [Machines.Calls.tookAbove, Whole.whole, Machines.Rfc.ofSteps])
            (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, Whole.whole, Machines.Rfc.ofSteps])
            (by
              simp only [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil,
                List.flatMap_singleton, Whole.whole, Machines.Rfc.ofSteps, List.forall₂_cons,
                RfcFormIpReading.ipReading, ipAddrOf_eq, hnh_f, hby_f, htos_f]
              exact ⟨⟨trivial, trivial, trivial⟩, List.Forall₂.nil⟩)
          refine ⟨s2, [.outUnsent f (sendRefusalOf why)], hunsent_ok,
            ⟨q2, hrun2, hinv2, by rw [hqr2]; exact hinv6_1, hkept2, ?_⟩,
            (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht'),
            onTime_of_runs mem c e4 e6 g4 g6 s1 s2 (l ++ E) _ q1 q2 hrun1 hinv1 hrun2 hinv2 _
                (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht')⟩
          rw [latest_append, latest_singleton_none _ _ rfl, ← hnow1, hnow2]; omega
        · -- `deferred`
          refine ⟨s1, [], rfl,
            (by rw [List.append_nil]; exact hrel1),
            (fun _ h => by cases h),
            fun hrec => by simpa using hrec⟩
    · -- `o = none`
      intro ho_none
      have hq1_nil : q1.owed = [] := honone ho_none
      refine ⟨fun hrec => ?_,
        fun _ => ⟨fun _ _ _ hdue => hdue, fun w hw_ok hw_max hrec => ?_⟩⟩
      · have hrec1 := onTime_of_runs mem c e4 e6 g4 g6 s s1 l E q q1 hrun hinv hrun1 hinv1 (r.clock l now) hat1 hrec
        obtain ⟨hlog1, _⟩ := not_overdue_of_recoverable mem c e4 e6 g4 g6 s1 (l ++ E) q1 hrun1 hinv1 _ hrec1
        refine recoverable_of_not_overdue mem c e4 e6 g4 g6 s1 (l ++ E) q1 hrun1 hinv1.toIpInv0 hlog1 _ ?_
        rintro ⟨k0, r0, hm0, _, hlt⟩
        have := hndue1 (k0, r0) hm0
        rw [← hclk] at this
        dsimp only at this hlt
        omega
      dsimp only [m] at hw_ok
      obtain ⟨w0, hw0_ok, _, _, _, _, hw0_max⟩ := wake_spec mem c e4 e6 g4 g6 s1 q1 hinv1
      rw [hw_ok, Result.ok.injEq] at hw0_ok; subst hw0_ok
      exact finished_of_nil mem c e4 e6 g4 g6 s1 (l ++ E) q1 hrun1
        (not_overdue_of_recoverable mem c e4 e6 g4 g6 s1 (l ++ E) q1 hrun1 hinv1 _ hrec).1 hq1_nil
        (hw0_max hq1_nil hw_max).1 hinv1.heldNone
  · -- `unblocked`
    intro s l h hrel
    exact ⟨s, rfl, hrel⟩
  · -- `wake`
    intro s l h hrel
    obtain ⟨q, hrun, hinv, _, _, _⟩ := hrel
    obtain ⟨w, hw_ok, hw_owed, _, hw_min, hw_max⟩ := wake_spec mem c e4 e6 g4 g6 s q hinv
    refine ⟨w, hw_ok, fun hrec t hnot => ?_⟩
    obtain ⟨hlog, _⟩ := not_overdue_of_recoverable mem c e4 e6 g4 g6 s l q hrun hinv _ hrec
    -- the log kept its deadlines, so `¬ Recoverable l t` means a reassembly is overdue at `t`
    have hov : q.Overdue (hostOf c e4 e6 g4 g6) t := by
      by_contra hno
      exact hnot (recoverable_of_not_overdue mem c e4 e6 g4 g6 s l q hrun hinv.toIpInv0 hlog t hno)
    obtain ⟨k, r0, hm, _, hlt⟩ := hov
    obtain ⟨hle, hlt_max⟩ := earliest_le_first_timeout mem c e4 e6 g4 g6 s q hinv (k, r0) hm
    have hle' : s.reasm.earliest.val ≤ r0.first + timeout (hostOf c e4 e6 g4 g6) k := hle
    have hmax_pos : 0 < U64.max := by simp [U64.max, U64.numBits]
    by_cases hnil : q.owed = []
    · have hwm := hw_min hnil
      exact ⟨fun h => by omega, by omega⟩
    · have h0 := hw_owed hnil
      exact ⟨fun h => by omega, by omega⟩
  · -- `progress`
    exact ip_progress_aux mem c e4 e6 g4 g6 hto_half

/-! ## Top theorem (`ip_meets_rfc`) and initial recoverability -/

/-- The empty log is recoverable from time `0` under `Whole.whole` for any host
configuration and choices. -/
theorem ip_recoverable_empty (cfg : HostConfig) (ch : Whole.Choices) :
    (Whole.whole cfg ch).Recoverable [] 0 :=
  IpLayerBuild.ip_recoverable_empty cfg ch

/-- **IP layer top theorem**: for every lawful storage instance and every
configuration accepted by `Ip.build`, the translated IP layer (`fictionet_layer_ip.Ip`)
meets `rfc/ip` (`Whole.whole`) in the Form 2 call form (`Machines.Calls.MeetsRfc`). -/
theorem ip_meets_rfc {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (hA4 : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst
      mem.coreconvertAsMutSelf_Addresses4SliceCidr4Inst)
    (hA6 : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst
      mem.coreconvertAsMutSelf_Addresses6SliceCidr6Inst)
    (hR4 : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst
      mem.coreconvertAsMutSelf_Routes4SliceRoute4Inst)
    (hR6 : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst
      mem.coreconvertAsMutSelf_Routes6SliceRoute6Inst)
    (hSl : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_SlotsSliceSlotInst
      mem.coreconvertAsMutSelf_SlotsSliceSlotInst)
    (hRe : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_ReassemblySliceU8Inst
      mem.coreconvertAsMutSelf_ReassemblySliceU8Inst)
    (hMs : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_MessagesSliceMessageInst
      mem.coreconvertAsMutSelf_MessagesSliceMessageInst)
    (hMb : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst
      mem.coreconvertAsMutSelf_MessageBytesSliceU8Inst)
    (config : Config) (limits : memory.Limits)
    (arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb)
    (addrs4 : Slice Cidr4) (addrs6 : Slice Cidr6)
    (groups4 : Slice U32) (groups6 : Slice U128)
    (s₀ : Ip M A4 A6 R4 R6 Sl Re Ms Mb)
    (start : Ip.build mem config limits arenas addrs4 addrs6 groups4 groups6 = ok (some s₀)) :
    ∃ Rel,
      Rel s₀ [] [] ∧
      Machines.Calls.MeetsRfc
        (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
          mem)
        ({ call := fun s now qy => do
             let x ← Ip.max_sizes4 mem s now qy
             ok (x, s)
           admits := fun _ _ => True } :
          Machines.Calls.Api (Ip M A4 A6 R4 R6 Sl Re Ms Mb)
            (U32 × U32 × U8) (U32 × U32))
        (FictionetSpec.Ip.Host.Whole.whole
          (RfcFormIpReading.ipHostOf config.gateway4 config.gateway6 config.hop_limit config.mtu
            config.reassembly_timeout_ms
            (addrs4.val.map fun e => (e.address, e.«prefix»))
            (addrs6.val.map fun e => (e.address, e.«prefix»))
            groups4.val groups6.val)
          RfcFormIpReading.ipHostChoices)
        RfcFormIpReading.ipReading
        RfcFormIpReading.ipMaxPacketLen
        RfcFormIpReading.ipBack
        RfcFormIpReading.ipBackUp
        Rel
        (fun rq n => n = rq.payload.val)
        (fun rd n => n = rd.bytes.val) := by
  have hlaws : MemLaws mem := ⟨hA4, hA6, hR4, hR6, hSl, hRe, hMs, hMb⟩
  obtain ⟨g4', g6', hcfg_eq, hinv0, hinv6_0, hnow0, _, hicmp_pos, hslots_pos, _, hto_half⟩ :=
    ip_build_spec mem hlaws config limits arenas addrs4 addrs6 groups4 groups6 s₀ start
  refine ⟨IpRelCore mem config addrs4.val addrs6.val g4' g6', ?_, ?_⟩
  · refine ⟨initialWholeState s₀.reasm.count.val s₀.host.icmp.count.val,
      .nil (initialWholeState_initial hslots_pos hicmp_pos), hinv0, hinv6_0, ?_, ?_⟩
    · exact
        { allowed := ⟨initialWholeState s₀.reasm.count.val s₀.host.icmp.count.val,
            .nil (initialWholeState_initial hslots_pos hicmp_pos)⟩
          below := rfl
          above := rfl
          up := .nil
          down := .nil }
    · rw [hnow0]; rfl
  · rw [← hcfg_eq]
    exact ip_meets_rfc_aux mem config addrs4.val addrs6.val g4' g6' hto_half

#print axioms IpLayerTop.ip_meets_rfc

/-! ## Direct RFC 791 / RFC 8200 / RFC 3168 reassembly delivery theorems

Standalone positive delivery theorems for IPv4 (`v4.reassembled` + `Ip.held`)
and IPv6 (`v6.reassembled` + `Ip.held`) with zero `layers/ip/verification/`
constants in their statements (passes `#rfc_acceptance` Check 2) and universal
over all configurations accepted by `Ip.build` (zero fixed MTU/buffer literals). -/

/-- **Positive RFC 791 / RFC 3168 IPv4 reassembly delivery theorem (`reasm4_delivers_rfc`)**:
universal over arbitrary host configurations accepted by `Ip.build`, memory
layouts, and fragment sets. When a completed IPv4 reassembly slot holds a
deliverable transport datagram, `v4.reassembled` MUST hold (never silently
drop) and `Ip.held` MUST deliver the reassembled datagram satisfying
`FictionetSpec.Ip.Ipv4Reassembly`. -/
theorem reasm4_delivers_rfc {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (hA4 : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst
      mem.coreconvertAsMutSelf_Addresses4SliceCidr4Inst)
    (hA6 : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst
      mem.coreconvertAsMutSelf_Addresses6SliceCidr6Inst)
    (hR4 : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst
      mem.coreconvertAsMutSelf_Routes4SliceRoute4Inst)
    (hR6 : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst
      mem.coreconvertAsMutSelf_Routes6SliceRoute6Inst)
    (hSl : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_SlotsSliceSlotInst
      mem.coreconvertAsMutSelf_SlotsSliceSlotInst)
    (hRe : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_ReassemblySliceU8Inst
      mem.coreconvertAsMutSelf_ReassemblySliceU8Inst)
    (hMs : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_MessagesSliceMessageInst
      mem.coreconvertAsMutSelf_MessagesSliceMessageInst)
    (hMb : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst
      mem.coreconvertAsMutSelf_MessageBytesSliceU8Inst)
    (config : Config) (limits : memory.Limits)
    (arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb)
    (addrs4 : Slice Cidr4) (addrs6 : Slice Cidr6)
    (groups4 : Slice U32) (groups6 : Slice U128)
    (s₀ : Ip M A4 A6 R4 R6 Sl Re Ms Mb)
    (start : Ip.build mem config limits arenas addrs4 addrs6 groups4 groups6 = ok (some s₀))
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (hhost : s.host = s₀.host)
    (now : U64) (atIdx : Usize)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (fs : List Ipv4Datagram) (first last : Ipv4Datagram) (hdr : Bytes)
    (hdm_le : s.reasm.data_max.val ≤ U16.max - 63)
    (hdm_mod : s.reasm.data_max.val % 8 = 0)
    (hhold_none : s.reasm.holding = s.reasm.count)
    (hat : atIdx.val < s.reasm.count.val)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hcnt_le : s.reasm.count.val ≤ ss.length)
    (hblen : s.reasm.count.val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8) ≤ bs.length)
    (hvl : atIdx.val < ss.val.length)
    (hgath : (ss.val[atIdx.val]'hvl).phase = .Gathering)
    (hv4 : (ss.val[atIdx.val]'hvl).key.version = .V4)
    (htot_ne : (ss.val[atIdx.val]'hvl).total ≠ reasm.UNKNOWN)
    (htot_le : (ss.val[atIdx.val]'hvl).total.val ≤ s.reasm.data_max.val)
    (h20 : 20 ≤ (ss.val[atIdx.val]'hvl).head.val)
    (h60 : (ss.val[atIdx.val]'hvl).head.val ≤ 60)
    (hfit_mtu : (ss.val[atIdx.val]'hvl).head.val + (ss.val[atIdx.val]'hvl).total.val ≤ config.mtu.val)
    (hhdr_eq :
      let off := atIdx.val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8)
      RfcFormIpReading.ipWire (bs.val.slice (off + 128 - (ss.val[atIdx.val]'hvl).head.val) (off + 128)) = hdr)
    (hihl : v4Ihl hdr * 4 = hdr.length)
    (hecn_fold : (ss.val[atIdx.val]'hvl).ecn.val =
      (fs.map (fun f => f.header.tos.toNat % 4)).foldl (fun acc x => acc ||| 2 ^ x) 0)
    (hecn_nomix : ¬ (0 ∈ fs.map (fun f => f.header.tos.toNat % 4) ∧
      3 ∈ fs.map (fun f => f.header.tos.toNat % 4)))
    (hfs_valid : ∀ f ∈ fs, ¬ Ipv4Whole f ∧ ∃ b, ¬ Ipv4MustReject b ∧ ipv4Meaning b = some f)
    (hfs_same : ∀ a ∈ fs, ∀ b ∈ fs, SameIpv4Datagram a b)
    (hfirst_in : first ∈ fs) (hfirst0 : fragStart first = 0)
    (hfirst_m : ipv4Meaning (hdr ++ first.payload) = some first)
    (hlast_in : last ∈ fs) (hlast_mf : last.header.mf = false)
    (hlast_end : fragEnd last = (ss.val[atIdx.val]'hvl).total.val)
    (hbody_cov : ∀ k < (ss.val[atIdx.val]'hvl).total.val, ∃ f ∈ fs,
      let off := atIdx.val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8)
      fragStart f ≤ k ∧ k < fragEnd f ∧
      (RfcFormIpReading.ipWire (bs.val.slice (off + 128) (off + 128 + (ss.val[atIdx.val]'hvl).total.val)))[k]? =
        f.payload[k - fragStart f]?)
    (hdeliver : ∀ code < 4,
      let off := atIdx.val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8)
      let host := RfcFormIpReading.ipHostOf config.gateway4 config.gateway6 config.hop_limit config.mtu
        config.reassembly_timeout_ms
        (addrs4.val.map fun e => (e.address, e.«prefix»))
        (addrs6.val.map fun e => (e.address, e.«prefix»))
        groups4.val groups6.val
      let full := reassembledEcn4 hdr (ss.val[atIdx.val]'hvl).total.val code ++
        RfcFormIpReading.ipWire (bs.val.slice (off + 128) (off + 128 + (ss.val[atIdx.val]'hvl).total.val))
      Accepted4 host full (RfcFormIpReading.ipCastOf (ss.val[atIdx.val]'hvl).cast) ∧
      v4Protocol full ≠ 1 ∧
      host.upper4 (v4Protocol full) = true) :
    ∃ s' pr dg d,
      v4.reassembled mem s now atIdx = ok (.Held, s') ∧
      Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held mem s' =
        ok (some (.Upward (.Transport pr dg))) ∧
      ipv4Meaning (RfcFormIpReading.ipWire dg.packet.val) = some d ∧
      Ipv4Reassembly fs d := by
  have hlaws : MemLaws mem := ⟨hA4, hA6, hR4, hR6, hSl, hRe, hMs, hMb⟩
  obtain ⟨g4', g6', hcfg_eq, hinv0, _, _, _, _, _, _, _⟩ :=
    ip_build_spec mem hlaws config limits arenas addrs4 addrs6 groups4 groups6 s₀ start
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv0.addr4
  have hdm65 : s.reasm.data_max.val ≤ 65472 := by
    have : U16.max = 65535 := by simp [U16.max, U16.numBits]
    omega
  have hceil : ceilDiv8 s.reasm.data_max.val = s.reasm.data_max.val / 8 := by unfold ceilDiv8; omega
  have hhead_rw : slotHeadBytes bs s.reasm.data_max.val atIdx.val (ss.val[atIdx.val]'hvl).head.val =
      bs.val.slice (atIdx.val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8) + 128 -
        (ss.val[atIdx.val]'hvl).head.val)
        (atIdx.val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8) + 128) := by
    unfold slotHeadBytes slotBase slotBytesNat; rw [hceil]
  have hdata_rw : slotDataBytes bs s.reasm.data_max.val atIdx.val (ss.val[atIdx.val]'hvl).total.val =
      bs.val.slice (atIdx.val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8) + 128)
        (atIdx.val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8) + 128 +
          (ss.val[atIdx.val]'hvl).total.val) := by
    unfold slotDataBytes slotBase slotBytesNat; rw [hceil]
  have hres := IpLayerV4.reasm4_delivers_internal mem config addrs4.val addrs6.val g4' g6'
    s now atIdx s4 ss bs fs first last hdr
    (by rw [hhost]; exact hinv0.cfgEq) hinv0.cfgOk
    (by rw [hhost]; exact hs4) (by rw [hhost]; exact hs4le) (by rw [hhost]; exact hs4eq)
    (by rw [hhost]; exact hinv0.groups4.1) (by rw [hhost]; exact hinv0.groups4.2)
    hSl hRe hdm65 hdm_mod hhold_none hat hss hbs hcnt_le hblen hvl hgath hv4 htot_ne htot_le
    h20 h60 hfit_mtu (by rw [hhead_rw, ← ipWire_eq_wire]; exact hhdr_eq) hihl
    hecn_fold hecn_nomix hfs_valid hfs_same hfirst_in hfirst0 hfirst_m hlast_in hlast_mf hlast_end
    (fun k hk => by rw [hdata_rw, ← ipWire_eq_wire]; exact hbody_cov k hk)
    (fun code hcode => by
      dsimp only
      rw [hdata_rw, ← ipWire_eq_wire, hcfg_eq, ← ipCastOf_eq]
      exact hdeliver code hcode)
  exact hres

/-- **Positive RFC 8200 / RFC 3168 IPv6 reassembly delivery theorem (`reasm6_delivers_rfc`)**:
universal over arbitrary host configurations accepted by `Ip.build`, memory
layouts, and fragment sets. When a completed IPv6 reassembly slot holds a
deliverable transport datagram, `v6.reassembled` MUST hold (never silently
drop) and `Ip.held` MUST deliver the reassembled datagram satisfying
`FictionetSpec.Ip.Ipv6Reassembly`. -/
theorem reasm6_delivers_rfc {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (hA4 : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst
      mem.coreconvertAsMutSelf_Addresses4SliceCidr4Inst)
    (hA6 : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst
      mem.coreconvertAsMutSelf_Addresses6SliceCidr6Inst)
    (hR4 : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst
      mem.coreconvertAsMutSelf_Routes4SliceRoute4Inst)
    (hR6 : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst
      mem.coreconvertAsMutSelf_Routes6SliceRoute6Inst)
    (hSl : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_SlotsSliceSlotInst
      mem.coreconvertAsMutSelf_SlotsSliceSlotInst)
    (hRe : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_ReassemblySliceU8Inst
      mem.coreconvertAsMutSelf_ReassemblySliceU8Inst)
    (hMs : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_MessagesSliceMessageInst
      mem.coreconvertAsMutSelf_MessagesSliceMessageInst)
    (hMb : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst
      mem.coreconvertAsMutSelf_MessageBytesSliceU8Inst)
    (config : Config) (limits : memory.Limits)
    (arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb)
    (addrs4 : Slice Cidr4) (addrs6 : Slice Cidr6)
    (groups4 : Slice U32) (groups6 : Slice U128)
    (s₀ : Ip M A4 A6 R4 R6 Sl Re Ms Mb)
    (start : Ip.build mem config limits arenas addrs4 addrs6 groups4 groups6 = ok (some s₀))
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (hhost : s.host = s₀.host)
    (now : U64) (atIdx : Usize)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (fs : List Ipv6Fragment) (first last : Ipv6Fragment)
    (hdm_le : s.reasm.data_max.val ≤ U16.max - 63)
    (hdm_mod : s.reasm.data_max.val % 8 = 0)
    (hhold_none : s.reasm.holding = s.reasm.count)
    (hat : atIdx.val < s.reasm.count.val)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hcnt_le : s.reasm.count.val ≤ ss.length)
    (hblen : s.reasm.count.val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8) ≤ bs.length)
    (hvl : atIdx.val < ss.val.length)
    (hgath : (ss.val[atIdx.val]'hvl).phase = .Gathering)
    (hv6 : (ss.val[atIdx.val]'hvl).key.version = .V6)
    (htot_ne : (ss.val[atIdx.val]'hvl).total ≠ reasm.UNKNOWN)
    (hhd_128 : (ss.val[atIdx.val]'hvl).head.val ≤ 128)
    (htot_le : (ss.val[atIdx.val]'hvl).total.val ≤ s.reasm.data_max.val)
    (h40 : 40 ≤ first.perFragment.length)
    (hhead_eq : (ss.val[atIdx.val]'hvl).head.val = first.perFragment.length)
    (hhdr_eq :
      let off := atIdx.val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8)
      RfcFormIpReading.ipWire (bs.val.slice (off + 128 - (ss.val[atIdx.val]'hvl).head.val) (off + 128)) =
        first.perFragment)
    (hfield_eq : (ss.val[atIdx.val]'hvl).field.val = first.nhField)
    (hfield_pos : first.nhField = 6 ∨ (40 ≤ first.nhField ∧ first.nhField < first.perFragment.length))
    (hnext_eq : (ss.val[atIdx.val]'hvl).next.val = first.nextHeader)
    (hpl_fit : first.perFragment.length - 40 + last.stop ≤ U16.max)
    (hecn_fold : (ss.val[atIdx.val]'hvl).ecn.val =
      (fs.map (fun f => v6TrafficClass f.perFragment % 4)).foldl (fun acc x => acc ||| 2 ^ x) 0)
    (hecn_nomix : ¬ (0 ∈ fs.map (fun f => v6TrafficClass f.perFragment % 4) ∧
      3 ∈ fs.map (fun f => v6TrafficClass f.perFragment % 4)))
    (hfirst_in : first ∈ fs) (hfirst0 : first.offset = 0)
    (hlast_in : last ∈ fs) (hlast_more : last.more = false)
    (hlast_stop : last.stop = (ss.val[atIdx.val]'hvl).total.val)
    (hfs_same : ∀ a ∈ fs, ∀ b ∈ fs, SameIpv6Packet a b)
    (hfs_no_ov : ∀ (i j : Nat) (a b : Ipv6Fragment), i ≠ j → fs[i]? = some a → fs[j]? = some b →
      ¬ Ipv6Overlap false a b)
    (hfs_le : ∀ f ∈ fs, f.stop ≤ last.stop)
    (hfs_last_eq : ∀ f ∈ fs, f.more = false → f.stop = last.stop)
    (hfs_cov : ∀ k < last.stop, ∃ f ∈ fs, f.start ≤ k ∧ k < f.stop)
    (hfs_win : ∀ a ∈ fs, ∀ b ∈ fs, b.arrival ≤ a.arrival + 60)
    (hbody_match : ∀ f ∈ fs,
      let off := atIdx.val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8)
      slice (RfcFormIpReading.ipWire (bs.val.slice (off + 128) (off + 128 + (ss.val[atIdx.val]'hvl).total.val)))
        f.start f.data.length = f.data)
    (hdeliver : ∀ code < 4,
      let off := atIdx.val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8)
      let host := RfcFormIpReading.ipHostOf config.gateway4 config.gateway6 config.hop_limit config.mtu
        config.reassembly_timeout_ms
        (addrs4.val.map fun e => (e.address, e.«prefix»))
        (addrs6.val.map fun e => (e.address, e.«prefix»))
        groups4.val groups6.val
      let plOrig := first.perFragment.length - 40 + last.stop
      let base := overwrite (overwrite first.perFragment first.nhField [UInt8.ofNat first.nextHeader]) 4
        (natBytes 2 plOrig)
      let hdr := overwrite base 1
        [UInt8.ofNat (byteAt base 1 / 64 * 64 + code * 16 + byteAt base 1 % 16)]
      let full := hdr ++
        RfcFormIpReading.ipWire (bs.val.slice (off + 128) (off + 128 + (ss.val[atIdx.val]'hvl).total.val))
      ∃ pr pos, Accepted6 host full pr pos ∧
        pr ≠ 58 ∧ pr ≠ 50 ∧ pr ≠ 51 ∧ host.upper6 pr = true) :
    ∃ s' pr dg,
      v6.reassembled mem s now atIdx = ok (.Held, s') ∧
      Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held mem s' =
        ok (some (.Upward (.Transport pr dg))) ∧
      Ipv6Reassembly false fs (RfcFormIpReading.ipWire dg.packet.val) := by
  have hlaws : MemLaws mem := ⟨hA4, hA6, hR4, hR6, hSl, hRe, hMs, hMb⟩
  obtain ⟨g4', g6', hcfg_eq, hinv0, _, _, _, _, _, _, _⟩ :=
    ip_build_spec mem hlaws config limits arenas addrs4 addrs6 groups4 groups6 s₀ start
  have hdm65 : s.reasm.data_max.val ≤ 65472 := by
    have : U16.max = 65535 := by simp [U16.max, U16.numBits]
    omega
  have hceil : ceilDiv8 s.reasm.data_max.val = s.reasm.data_max.val / 8 := by unfold ceilDiv8; omega
  have hhead_rw : slotHeadBytes bs s.reasm.data_max.val atIdx.val (ss.val[atIdx.val]'hvl).head.val =
      bs.val.slice (atIdx.val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8) + 128 -
        (ss.val[atIdx.val]'hvl).head.val)
        (atIdx.val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8) + 128) := by
    unfold slotHeadBytes slotBase slotBytesNat; rw [hceil]
  have hdata_rw : slotDataBytes bs s.reasm.data_max.val atIdx.val (ss.val[atIdx.val]'hvl).total.val =
      bs.val.slice (atIdx.val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8) + 128)
        (atIdx.val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8) + 128 +
          (ss.val[atIdx.val]'hvl).total.val) := by
    unfold slotDataBytes slotBase slotBytesNat; rw [hceil]
  exact IpLayerV6.reasm6_delivers_internal mem config addrs4.val addrs6.val g4' g6'
    s now atIdx ss bs fs first last hinv0.cfgOk hSl hRe hdm65 hdm_mod hhold_none hat
    hss hbs hcnt_le hblen hvl hgath hv6 htot_ne hhd_128 htot_le h40 hhead_eq
    (by rw [hhead_rw, ← ipWire_eq_wire]; exact hhdr_eq)
    hfield_eq hfield_pos hnext_eq hpl_fit hecn_fold hecn_nomix
    hfirst_in hfirst0 hlast_in hlast_more hlast_stop hfs_same hfs_no_ov hfs_le hfs_last_eq
    hfs_cov hfs_win
    (fun f hf => by rw [hdata_rw, ← ipWire_eq_wire]; exact hbody_match f hf)
    (fun code hcode => by
      dsimp only
      rw [hdata_rw, ← ipWire_eq_wire, hcfg_eq]
      exact hdeliver code hcode)

#print axioms IpLayerTop.reasm4_delivers_rfc
#print axioms IpLayerTop.reasm6_delivers_rfc

end IpLayerTop
