import IpLayer.Lemmas.DropTo
import IpLayer.Lemmas.V6.Reasm.Turns6
import IpLayer.Top.Fragment.HeldTaking6
import IpLayer.Top.Fragment.Release6
import IpLayer.Top.Fragment.Steps6
import IpLayer.Top.Routed.Event6
import IpLayer.Top.Routed.Frame
import IpLayer.Top.Routed.Upper6

/-! # IP holds a packet put together from fragments -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerAcceptance.Runs

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState} {now : U64}

/-- What the host takes in is an address the routes give it. -/
theorem takenFor6_takes {p : List UInt8} : ∀ d, (st.takenFor6 c₀ now p).v6 = some d → st.takes6 now d = true := by
  intro d named
  unfold IpEvolvedState.takenFor6 at named
  dsimp only at named
  split at named
  · rename_i takes
    cases named
    simp only [Bool.and_eq_true] at takes
    exact takes.1.2
  · cases named

/-- It is an address for one interface. -/
theorem takenFor6_unicast {p : List UInt8} (d : U128) (named : (st.takenFor6 c₀ now p).v6 = some d) :
    unicastSource6 d = true := by
  have takes := takenFor6_takes d named
  simp only [IpEvolvedState.takes6, Bool.and_eq_true] at takes
  exact takes.1.2

/-- It is the packet's destination. -/
theorem takenFor6_destination {p : List UInt8} {destination : U128}
    (to_ : destination6 p = natBytes 16 destination.val) :
    ∀ d, (st.takenFor6 c₀ now p).v6 = some d → d = destination := by
  intro d named
  unfold IpEvolvedState.takenFor6 at named
  dsimp only at named
  split at named
  · cases named
    rw [to_, addr6_natBytes]
  · cases named

/-- Without the held reassembly of `k`, the table is as before that came. -/
theorem released_of_filter {q : Whole.State} {k : Key} {entries : List (Key × Reassembly)} (free : q.held = none)
    (others : entries.filter (fun e => decide (e.1 ≠ k)) = q.reasm.filter fun e => decide (e.1 ≠ k)) :
    released { q with reasm := entries, held := some k } k =
      { q with reasm := q.reasm.filter fun e => decide (e.1 ≠ k) } := by
  unfold released
  simp only [↓reduceIte, free, others]

open scoped Classical in
/-- What `v6.held` reads of the packet `made`, put together in `st`, is what the event that ends its reassembly hands
up. A packet for a transport is handed up as it is in the slot. -/
theorem reads_held6 {k : Key} {entry : Reassembly} {made : Slice U8} {cast : fictionet_interface_packets.LinkCast}
    (cfgOk : RoutedConfigOk h.config h.addresses4 h.addresses6 h.groups4 h.groups6) (host : st.hostConfig c₀ = h.host)
    (loopback : st.q.loopback = h.config.loopback) (aged : st.q.aged = now.val) (inside : (k, entry) ∈ st.q.reasm)
    (whole : Completes6 k entry (wire made.val) (cast != .Unicast)) (length : limit6 (wire made.val) = made.length)
    (short : made.length ≤ 65575)
    (addressed : Addressed6 (hostConfigTaking h.host (st.takenFor6 c₀ now (wire made.val))) (wire made.val))
    {above : RfcFormIpReading.IpLayerUp} (held : v6.held cast made = ok (some above)) :
    ∃ ev up, ((∃ out, ev = .completeReasm6 k (wire made.val) (cast != .Unicast) out) ∨
        ∃ out act, ev = .completeReasmIcmp6 now.val k (wire made.val) (cast != .Unicast) out act []) ∧
      ReasonedStep c₀ st (routedEv ev now (st.takenFor6 c₀ now (wire made.val)) none) { st with q := released st.q k } ∧
      ipNativeRoutedUp c₀ (routedEv ev now (st.takenFor6 c₀ now (wire made.val)) none) = [up] ∧ ReadUp6 above up ∧
      WellFormed6 (wire made.val) ∧
      ∀ protocol d, above = .Upward (.Transport protocol d) → d.packet = made ∧ d.link = cast := by
  have to_ : destination6 (wire made.val) = natBytes 16 (⟨BitVec.ofNat 128 (v6Dst (wire made.val))⟩ : U128).val := by
    rw [destination6_eq _ (by rw [wire_length]; unfold limit6 at length; exact (by omega : 40 ≤ made.length))]
    exact congrArg (natBytes 16) (Nat.mod_eq_of_lt (beNat_lt (wire made.val) 24 16)).symm
  let taken := st.takenFor6 c₀ now (wire made.val)
  let wide := hostConfigTaking h.host taken
  have small : ∀ {pr pos}, Accepted6 wide (wire made.val) pr pos →
      ¬ Dropped6 (hostConfigTaking (st.hostConfig c₀) taken) st.q.loopback (wire made.val) :=
    fun accepted => by rw [host, loopback]; exact accepted.not_dropped (by omega)
  have step : ∀ {ev : Whole.Ev}, ¬ ev.SetsHost → ¬ ev.Reconfig → endsReasm4 ev = false → ev.readsIds4 = false →
      st.after ev (released st.q k) = { st with q := released st.q k } →
      TakenStep wide h.host ipChoices st.q ev (released st.q k) →
      IpNativeRoutedStep c₀ st (routedEv ev now taken none)
        { st with q := released st.q k } := fun quiet ordinary other silent stays run =>
    routedEv_step (router := none) to_ quiet ordinary other (fun _ => .inl aged.symm) nofun
      (by rw [host]; exact run) silent stays
  obtain ⟨n, z, body, code, key, live, fits, finished, bytes, ecn, full, group⟩ := whole
  obtain ⟨_, run, post⟩ :=
    v6_held_taking (c := h.config) (configOk_withTaken6 cfgOk takenFor6_unicast) rfl cast made addressed
  cases Library.ok_inj (run.symm.trans held)
  rcases post with ⟨pr, record, received, noIcmp, reads, delivered⟩ |
    ⟨pos, out, pr, x, accepted, received, reads, answer, -⟩
  · obtain ⟨_, accepted, _⟩ := id received
    refine ⟨.completeReasm6 k (wire made.val) (cast != .Unicast) (.transport pr record), .upward (.transport pr record),
      .inl ⟨_, rfl⟩, ⟨step (by not_sets_host) id rfl rfl rfl ⟨entry, n, z, body, code, inside, key, live, fits, finished, bytes,
        ecn, full, group, received, noIcmp,
        fun position kept => (Whole.Accepted6.not_fragment accepted position kept).elim, rfl⟩, ?_,
        owedByRoute_none rfl⟩, by rw [(routedEv_shows _ _ _ _).2.2.1]; rfl, reads, accepted.1, fun protocol d same => ?_⟩
    · unfold Reasoned6
      rw [routedEv_rule]
      exact small accepted
    · obtain ⟨packet, link, -⟩ := delivered protocol d same
      rw [length, List.take_of_length_le (wire_length made.val).le] at packet
      exact ⟨(Slice.eq_iff _ _).mpr (IpLayerDropTo.wire_inj packet), link⟩
  · refine ⟨.completeReasmIcmp6 now.val k (wire made.val) (cast != .Unicast) out (.toUpperLayer pr x) [], .upward out,
      .inr ⟨_, _, rfl⟩, ⟨step (by not_sets_host) id rfl rfl rfl ⟨entry, n, z, body, code, inside, key, live, fits, finished,
        bytes, ecn, full, group, received, pos, st.q.paths, st.q.sent6Frag, accepted, answer st.q _ _ _ _,
        by simp [released]⟩, ?_, owedByRoute_none rfl⟩, ?_, reads, accepted.1, ?_⟩
    · unfold Reasoned6
      rw [routedEv_rule]
      refine ⟨small accepted, ?_⟩
      rintro ⟨position, here, -, -, _, _, _, _, asks⟩
      rw [host] at here
      cases accepted.2.2.symm.trans here
      cases out with
      | none => rcases above with (_ | _) | _ <;> exact reads.elim
      | transport => exact received.elim
      | error =>
        obtain ⟨_, again, -, -, _, _, quotes, -⟩ := received
        cases accepted.2.2.symm.trans again.2.2
        rw [icmp6Message_eq_of_meaning _ _ asks] at quotes
        cases quotes
    · rw [(routedEv_shows _ _ _ _).2.2.1]
      cases out with
      | none => rcases above with (_ | _) | _ <;> exact reads.elim
      | _ => rfl
    · rintro protocol d rfl
      cases out with
      | transport => exact received.elim
      | _ => exact reads.elim

/-- The table changes to `free`, which has the reassemblies `kept` of before. -/
theorem RoutedAt.freed (at_ : RoutedAt mem c₀ h s st) {free : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {kept : List (Key × Reassembly)} {tables : HostConfig} (inv : ReasmInv mem tables free kept)
    (part : ∀ e ∈ kept, e ∈ st.q.reasm) (count : free.count = s.reasm.count)
    (data_max : free.data_max = s.reasm.data_max) (holding : free.holding = s.reasm.holding) :
    RoutedAt mem c₀ h { s with reasm := free } { st with q := { st.q with reasm := kept } } :=
  { at_ with
    inv := at_.inv.ending inv part count data_max holding
    stored := fun k entry member => at_.stored k entry (part _ member)
    unfinished := fun e member => at_.unfinished e (part e member) }

open scoped Classical in
/-- **IP holds the packet `made`** that the reassembly `entry` of `k` makes, in the slot `i` of the table `table`. `s`
and `st` are the states before the last fragment came, at the time of the call; `entries` are the reassemblies with `k`
updated in place. -/
theorem RoutedAt.holds6 (at_ : RoutedAt mem c₀ h s st) (aged : st.q.aged = now.val)
    {table : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {i : Usize} {k : Key} {entry : Reassembly}
    {entries : List (Key × Reassembly)} (distinct : entries.Pairwise fun a b => a.1 ≠ b.1)
    (stored : (k, entry) ∈ entries)
    (others : entries.filter (fun e => decide (e.1 ≠ k)) = st.q.reasm.filter fun e => decide (e.1 ≠ k))
    {tables : HostConfig} (inv : ReasmHeldInv mem tables table (st.q.reasm.filter fun e => decide (e.1 ≠ k)) i k)
    (count : table.count = s.reasm.count)
    (data_max : table.data_max = s.reasm.data_max) {cast : fictionet_interface_packets.LinkCast}
    (slot : ∀ slots, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref table.slots = ok slots →
      ∃ within : i.val < slots.val.length, (slots.val[i.val]'within).key.version = .V6 ∧
        (slots.val[i.val]'within).cast = cast)
    {made : Slice U8} (unit : reasm.Reassembly.unit mem table i = ok made)
    (whole : Completes6 k entry (wire made.val) (cast != .Unicast)) (length : limit6 (wire made.val) = made.length)
    (short : made.length ≤ 65575)
    (addressed : Addressed6 (hostConfigTaking h.host (st.takenFor6 c₀ now (wire made.val))) (wire made.val))
    {above : fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))} (held : v6.held cast made = ok (some above)) :
    Holds6 mem c₀ h now (st.takenFor6 c₀ now (wire made.val)) { s with reasm := table }
      { st with q := { st.q with reasm := entries, held := some k } } := by
  have left := released_of_filter at_.inv.heldNone others
  obtain ⟨free, frees⟩ := reasm_release_spec mem tables table _ i k inv
  have slot6 : HeldSlot6 mem { s with reasm := table } i cast made := inv.slot6 slot unit
  obtain ⟨ev, up, kind, step, tells, reads, formed, packet⟩ := reads_held6
    (st := { st with q := { st.q with reasm := entries, held := some k } })
    at_.inv.cfgOk at_.host at_.inv.loopback aged stored
    whole length short addressed held
  obtain ⟨n, z, body, code, key, live, fits, finished, bytes, ecn, full, group⟩ := whole
  refine ⟨k, wire made.val, _, ev, above, up, { s with reasm := free }, rfl,
    ⟨entry, n, z, body, code, stored, key, live, fits, finished, bytes,
      ecn, full, group⟩, rfl, fun e inside same => ?_, kind, step, tells, slot6.held.trans held, reads,
    fun protocol d same => ?_, ?_, rfl,
    slot6.release (Nat.lt_of_lt_of_le (by decide) (wire_length made.val ▸ formed.1)) formed.2.1 frees.ok_eq packet⟩
  · cases e with
    | mk k' r' =>
      dsimp only at same ⊢
      subst same
      rw [pairwise_unique_val distinct inside stored]
      exact ⟨n, z, finished⟩
  · obtain ⟨rfl, rfl⟩ := packet protocol d same
    exact ⟨rfl, by unfold IpLayerV4.castOf; cases d.link <;> simp [bne, BEq.beq]⟩
  · rw [left]
    exact at_.freed frees.inv (fun _ inside => (List.mem_filter.mp inside).1) (frees.count_eq.trans count)
      (frees.data_max_eq.trans data_max) (by rw [frees.holding_count, frees.count_eq, count, at_.inv.holdNone])

end IpLayerTop
