import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Lemmas.V6.Reasm.V6HeldData
import IpLayer.Step.V4.Reasm
import IpLayer.Top.Rfc.IpRelCore

/-! # What lets a held datagram go

`IpRestable l`: the log `l` runs to a state the IP layer can be in, one it may hold in its own memory
between the calls of one arrival included. `IpHeldRests l now`: from a log that ends holding a gathered
datagram, one event of the host's own at `now` leads to such a state, on time. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open IpLayerSend IpLayerV4 IpLayerV6 IpLayerId4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- The log `l` runs, with its record of draws, to a state `IpInv0` holds of. -/
def IpRestable (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Whole.Hosts)
    (c₀ : Config) (e4 : List Cidr4) (g4 : List U32) (g6 : List U128) (ct : Whole.State → Prop)
    (l : List Whole.Ev) : Prop :=
  ∃ (c : Config) (e6 : Addresses6) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State),
    GatewayOf c₀ c ∧ DrawsRun H ct (counterOf c) (hostIds s.host) l q ∧ H.now q = hostOf c e4 e6 g4 g6 ∧
      IpInv0 mem c e4 e6 g4 g6 s q

/-- Events of the host's own at the call `now` lead from the log `l` to a restable one, on time. -/
def IpHeldRests (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Whole.Hosts)
    (c₀ : Config) (e4 : List Cidr4) (g4 : List U32) (g6 : List U128) (ct : Whole.State → Prop)
    (now : U64) (l : List Whole.Ev) : Prop :=
  let r := Whole.wholeAnyIds4 H ipChoices
  ∃ es, (∀ e ∈ es, r.Own e) ∧ r.At (r.clock l now) es ∧
    Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now) ∧
    IpRestable mem H c₀ e4 g4 g6 ct (l ++ es)

/-- A related state is restable. -/
theorem IpRelHosts.restable
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {H : Whole.Hosts}
    {c₀ : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128} {ct : Whole.State → Prop}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv}
    (r : IpRelHosts mem H c₀ e4 g4 g6 ct s l h) : IpRestable mem H c₀ e4 g4 g6 ct l := by
  obtain ⟨c, e6, hc, q, hrq⟩ := r
  exact ⟨c, e6, s, q, hc, hrq.runs, hrq.host.now, hrq.inv.toIpInv0⟩

/-- One event of the host's own that lets the held datagram go is enough. -/
theorem ipHeldRests_of_step
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {H : Whole.Hosts}
    {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop} (hc : GatewayOf c₀ c)
    {sN : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q qN : Whole.State} {l : List Whole.Ev} {now : U64}
    {ev : Whole.Ev} {i : Ids4} (hrun : DrawsRun H ct (counterOf c) i l q) (hH : HostIs mem H q (hostOf c e4 e6 g4 g6))
    (sound : ∀ k r, (k, r) ∈ q.reasm → (¬ ∃ n z, Finished r n z) → IpLayerRuns.Sound r)
    (step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q ev qN) (inv : IpInv0 mem c e4 e6 g4 g6 sN qN)
    (ids : IdsStep c q i ev qN (hostIds sN.host))
    (own : (Whole.wholeAnyIds4 H ipChoices).Own ev)
    (time : (Whole.wholeAnyIds4 H ipChoices).time ev = none ∨
      (Whole.wholeAnyIds4 H ipChoices).time ev = some ((Whole.wholeAnyIds4 H ipChoices).clock l now)) :
    IpHeldRests mem H c₀ e4 g4 g6 ct now l := by
  obtain ⟨hrun', hH'⟩ := runs_snoc_nr hrun hH step
    (Whole.not_reconfig_of_below_nil (H := H) (ch := ipChoices) own.1 own.2)
    (Whole.not_setsHost_of_above_nil (H := H) (ch := ipChoices) own.2) ids
  have at' : (Whole.wholeAnyIds4 H ipChoices).At ((Whole.wholeAnyIds4 H ipChoices).clock l now) [ev] := by
    intro e he t' ht'
    simp only [List.mem_singleton] at he
    subst he
    rcases time with none' | some'
    · rw [none'] at ht'; cases ht'
    · rw [some', Option.some.injEq] at ht'; exact ht'.symm
  exact ⟨[ev], fun e he => by simp only [List.mem_singleton] at he; subst he; exact own, at',
    onTime_of_runs_sound mem H c e4 e6 g4 g6 sN l [ev] q qN hrun.runs sound hH'.now hrun'.runs inv _ at',
    c, e6, sN, qN, hc, hrun', hH'.now, inv⟩

theorem V4HeldData.rests
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {H : Whole.Hosts}
    {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop} (hc : GatewayOf c₀ c)
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} {l : List Whole.Ev} (now : U64)
    (hrun : DrawsRun H ct (counterOf c) (hostIds s.host) l q) (hH : HostIs mem H q (hostOf c e4 e6 g4 g6))
    (hd : V4HeldData mem c e4 e6 g4 g6 s q) : IpHeldRests mem H c₀ e4 g4 g6 ct now l := by
  obtain ⟨ev, _, done⟩ := hd.completed_step ((Whole.wholeAnyIds4 H ipChoices).clock l now)
  exact ipHeldRests_of_step hc hrun hH (held_sound hrun.runs hd.memQ hd.finished hd.hostInv.sound)
    done.step hd.hostInv (.still done.silent4) ⟨Whole.io_below (H' := H) done.below, Whole.io_above (H' := H) done.above⟩
    (done.time.imp (Whole.io_time (H' := H)) (Whole.io_time (H' := H)))

/-- Passing up the held IPv6 datagram, by an event of the host's own at `t`. -/
theorem V6HeldData.completed_step
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {H : Whole.Hosts}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (hd : V6HeldData mem c e4 e6 g4 g6 s q) (t : Nat) :
    ∃ (ev_comp : Whole.Ev) (qN : Whole.State),
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q ev_comp qN ∧ ev_comp.Silent4 ∧
      IpInv0 mem c e4 e6 g4 g6 s qN ∧
      (Whole.wholeAnyIds4 H ipChoices).Own ev_comp ∧
      ((Whole.wholeAnyIds4 H ipChoices).time ev_comp = none ∨
       (Whole.wholeAnyIds4 H ipChoices).time ev_comp = some t) := by
  let q_filt : Whole.State := { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ hd.k)), held := none }
  rcases hd.outcome with ⟨pr, rec6, hrecv, hno58, _, _⟩ | ⟨pos, out, pr, x, hacc58, hrecv, _, hans, _⟩
  · refine ⟨.completeReasm6 hd.k (wire hd.unit.val) (hd.cast != .Unicast) (.transport pr rec6), q_filt,
      ⟨hd.r, hd.n, hd.z, hd.body, hd.code, hd.memQ, hd.kV6, hd.notAbandoned, hd.notTooLong,
        hd.finished, hd.reasmBody, hd.reasmEcn, hd.fullEq, hd.linkEq, hrecv, hno58,
        fun position kept => (Whole.Accepted6.not_fragment hrecv.choose_spec.1 position kept).elim,
        by simp [q_filt, hd.heldEq]⟩,
      rfl, hd.hostInv, ⟨rfl, rfl⟩, Or.inl rfl⟩
  · refine ⟨.completeReasmIcmp6 t hd.k (wire hd.unit.val) (hd.cast != .Unicast) out (.toUpperLayer pr x) [],
      q_filt,
      ⟨hd.r, hd.n, hd.z, hd.body, hd.code, hd.memQ, hd.kV6, hd.notAbandoned, hd.notTooLong,
        hd.finished, hd.reasmBody, hd.reasmEcn, hd.fullEq, hd.linkEq, hrecv, pos,
        q.paths, q.sent6Frag,
        hacc58, hans q t q.paths q.sent6 q.sent6Frag, by simp [q_filt, hd.heldEq]⟩,
      rfl, hd.hostInv, ⟨rfl, rfl⟩, Or.inr rfl⟩

theorem V6HeldData.rests
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {H : Whole.Hosts}
    {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop} (hc : GatewayOf c₀ c)
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} {l : List Whole.Ev} (now : U64)
    (hrun : DrawsRun H ct (counterOf c) (hostIds s.host) l q) (hH : HostIs mem H q (hostOf c e4 e6 g4 g6))
    (hd : V6HeldData mem c e4 e6 g4 g6 s q) : IpHeldRests mem H c₀ e4 g4 g6 ct now l := by
  obtain ⟨ev, qN, step, silent, inv, own, time⟩ := V6HeldData.completed_step (H := H) hd
    ((Whole.wholeAnyIds4 H ipChoices).clock l now)
  exact ipHeldRests_of_step hc hrun hH (held_sound hrun.runs hd.memQ hd.finished hd.hostInv.sound)
    step inv (.still silent) own time

end IpLayerTop
