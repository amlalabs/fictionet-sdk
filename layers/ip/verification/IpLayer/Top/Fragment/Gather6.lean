import IpLayer.Lemmas.V6.Arrive.V6NestedGather
import IpLayer.Top.Fragment.Kept6
import IpLayer.Top.Fragment.Nested6
import IpLayer.Top.Fragment.Reassembled6
import IpLayer.Top.Fragment.Unread6

/-! # `v6.gather` on a host with any static routes

`RoutedAt.gather6`: a fragment that IP takes in does what the steps of `Fragment6` say. One that makes a datagram
whole may leave a fragment again, which goes to the table without that datagram's reassembly, so there are fewer. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV6 IpLayerReassemble IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines

set_option autoImplicit false
open scoped Classical

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState} {now : U64}

/-- After the steps `first`, which take nothing, the fragment does what it does from there. -/
private theorem Fragment6.after {p : List UInt8} {group : Bool} {st1 st' : IpEvolvedState}
    {a : fictionet_core.layer.Arrival RfcFormIpReading.IpLayerUp fictionet_interface_packets.Taken}
    {s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {before es : List IpNativeRoutedEv}
    (post : Fragment6 mem c₀ h now p group st1 a s' es st') (first : ReasonedRun c₀ st before st1)
    (quiet : ∀ e ∈ before, Between now.val e) (taken : st1.takenFor6 c₀ now p = st.takenFor6 c₀ now p) :
    Fragment6 mem c₀ h now p group st a s' (before ++ es) st' := by
  have all : ∀ {more}, (∀ e ∈ more, Between now.val e) → ∀ e ∈ before ++ more, Between now.val e :=
    fun each e inside => (List.mem_append.mp inside).elim (quiet e) (each e)
  cases post with
  | dropped then_ each kind drop left =>
    rw [taken] at drop ⊢
    rw [← List.append_assoc]
    exact .dropped (IpLayerExpire.runs_append first then_) (all each) kind drop left
  | kept then_ each keep rest =>
    rw [taken] at keep rest ⊢
    rw [← List.append_assoc]
    exact .kept (IpLayerExpire.runs_append first then_) (all each) keep rest

variable {cast : fictionet_interface_packets.LinkCast} {p : Slice U8} {position field : Nat} {tables : HostConfig}
  {answer : Option Usize} {r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- What becomes of the fragment that `v6.keep` read, when a fragment does as `Gathers6` says in a smaller table. -/
private theorem RoutedAt.keeps6 (at_ : RoutedAt mem c₀ h s st) (again : callNow now = now) (clock : s.host.now = now)
    (aged : st.q.aged = now.val) {destination : U128} (to_ : destination6 (wire p.val) = natBytes 16 destination.val)
    (long : 40 ≤ (wire p.val).length)
    (addressed : Addressed6 (hostConfigTaking h.host (st.takenFor6 c₀ now (wire p.val))) (wire p.val))
    (native : protocolConfig6 tables = protocolConfig6 h.host)
    (some_ : (piece6 (wire p.val) (limit6 (wire p.val)) position).bytes ≠ []) (near : position ≤ 128)
    (fits : (piece6 (wire p.val) (limit6 (wire p.val)) position).finish ≤ s.reasm.data_max.val)
    (keeps : Keeps6 mem tables (hostConfigTaking h.host (st.takenFor6 c₀ now (wire p.val))) st.q now.val (wire p.val)
      (cast != .Unicast) position field s.reasm answer r')
    (smaller : ∀ {s0 st0}, RoutedAt mem c₀ h s0 st0 → s0.host.now = now → st0.q.reasm.length < st.q.reasm.length →
      ∀ {cast made header at_f},
        fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes made =
          ok (.Ok header) → header.tail = .Fragment at_f →
        Addressed6 (hostConfigTaking h.host (st0.takenFor6 c₀ now (wire made.val))) (wire made.val) →
        Gathers6 mem c₀ h now s0 st0 cast made header at_f) :
    ∃ a s' es st', (match answer with
        | none => ok (.Done, { s with reasm := r' })
        | some i => v6.completed mem { s with reasm := r' } now i) = ok (a, s') ∧
      Fragment6 mem c₀ h now (wire p.val) (cast != .Unicast) st a s' es st' ∧ Stays6 c₀ now s st s' es st' := by
  have room : room6 (hostConfigTaking h.host (st.takenFor6 c₀ now (wire p.val))) st.q = s.reasm.data_max.val := by
    rw [room6, at_.inv.reassemblyData4]; rfl
  have slots := at_.inv.slotsFrozen
  have keep : ∀ {q1}, Whole.Step (hostConfigTaking h.host (st.takenFor6 c₀ now (wire p.val))) ipChoices st.q
        (.frag6 now.val (wire p.val) (cast != .Unicast) position field) q1 → q1.owed = st.q.owed →
      (st.q.reasm.filter fun e => decide (e.1 ≠ .v6 (source6 (wire p.val)) (destination6 (wire p.val))
        (fragId (wire p.val) position))).length < s.reasm.count.val →
      ReasonedStep c₀ st (routedEv (.frag6 now.val (wire p.val) (cast != .Unicast) position field) now
        (st.takenFor6 c₀ now (wire p.val)) none) { st with q := q1 } := fun step owed slot =>
    reasonedStep6 to_ aged (by not_sets_host) id rfl rfl (by rw [at_.host]; exact step) owed (by
      unfold Reasoned6
      rw [routedEv_rule, at_.host, aged]
      exact frag6_told step at_.inv.loopback some_ near (room ▸ fits) (slots ▸ slot))
  cases keeps with
  | full step =>
    refine ⟨_, s, _, st, rfl, .dropped (.nil rfl) (List.forall_mem_nil _) (.inr rfl)
      (reasonedStep6 to_ aged (by not_sets_host) id rfl rfl (by rw [at_.host]; exact step) rfl ?_) at_, rfl, rfl, rfl, rfl,
      .inr clock⟩
    obtain ⟨-, ⟨position, ⟨-, -, ⟨field, walk⟩, queueable⟩, all, others⟩, -⟩ := step
    unfold Reasoned6
    rw [routedEv_rule, at_.host, aged]
    exact .inr (.inr ⟨position, field, walk, queueable, .inr (.inr (.inr
      ⟨fun e inside => (others e inside).1, all, fun e inside => (others e inside).2⟩))⟩)
  | waits step next open_ =>
    have slot : (st.q.reasm.filter fun e => decide (e.1 ≠ .v6 (source6 (wire p.val)) (destination6 (wire p.val))
        (fragId (wire p.val) position))).length < s.reasm.count.val := by
      obtain ⟨-, -, -, -, -, _, -, ⟨-, same⟩ | ⟨-, same⟩⟩ := id step
      all_goals
        have entries := congrArg Whole.State.reasm same
        dsimp only at entries
        rw [← next.count]
        exact IpLayerExpire.slot_was_free (entries ▸ next.inv)
    exact ⟨_, _, _, _, rfl, .kept (.nil rfl) (List.forall_mem_nil _) (keep step rfl slot)
      ⟨[], [], _, rfl, .nil rfl, List.forall_mem_nil _, .inl ⟨rfl, rfl, rfl, next.routed native at_ open_⟩⟩,
      rfl, rfl, rfl, rfl, .inr clock⟩
  | @ends _ k entry q1 keyed step stored unfit slot rest next =>
    have left : RoutedAt mem c₀ h { s with reasm := r' } { st with q := { st.q with
        reasm := st.q.reasm.filter fun e => decide (e.1 ≠ k) } } :=
      next.routed native at_ fun e inside => at_.unfinished e (List.mem_filter.mp inside).1
    obtain ⟨table, held, rfl⟩ : ∃ table held, q1 = { st.q with reasm := table, held } := by
      refine ⟨q1.reasm, q1.held, ?_⟩
      cases q1
      simp only [Whole.State.mk.injEq] at rest ⊢
      simp only [rest, and_self]
    have same : ({ st with q := { st.q with reasm := table, held } } : IpEvolvedState).takenFor6 c₀ now (wire p.val) =
        st.takenFor6 c₀ now (wire p.val) := rfl
    have drop := reasonedStep6 (c₀ := c₀) (st := { st with q := { st.q with reasm := table, held } }) to_ aged
      (ev := .dropReasm6 k) (by not_sets_host) id rfl rfl
      (StepDropReasm6Facts.step_of stored ⟨_, _, _, keyed⟩ (unfit.reason _ _ _) rest) (congrArg Whole.State.owed rest).symm (by
        unfold Reasoned6
        rw [routedEv_rule]
        refine ⟨entry, stored, unfit.imp_right fun ⟨last, extra, past⟩ => .inl ?_⟩
        exact ⟨last, past.final_mem, past.final, extra, past.mem, past.past⟩)
    rw [same] at drop
    refine ⟨_, _, _, _, rfl, .kept (.nil rfl) (List.forall_mem_nil _) (keep step rfl (keyed ▸ slot))
      ⟨[], _, _, rfl, .nil rfl, List.forall_mem_nil _, .inr (.inl ⟨rfl, left, [], _, .dropReasm6 k, none, rfl, .nil rfl,
        List.forall_mem_nil _, trivial, ?_, drop⟩)⟩,
      rfl, rfl, rfl, rfl, .inr clock⟩
    rw [(routedEv_shows _ _ _ _).2.2.1]; rfl
  | @whole _ i k entry entries octets keyed step next finished fewer =>
    have kept := keep step rfl (by rw [← next.count, ← keyed]; exact IpLayerExpire.slot_was_free next.inv)
    rcases at_.reassembled6 again clock aged next finished long
        (fun _ _ _ same => (Key.v6.inj (keyed.symm.trans same)).2.1) addressed with
      ⟨a, s', es, st', run, last, same, routes, six, redirect, late⟩ |
      ⟨r_made, r_free, cast', made, header, at_f, nested, there, left⟩
    · exact ⟨a, s', _, st', v6_completed_once run, .kept (.nil rfl) (List.forall_mem_nil _) kept
        ⟨[], es, _, rfl, .nil rfl, List.forall_mem_nil _, last⟩, same, routes, six, redirect, .inr late⟩
    · have taken : ({ st with q := { st.q with reasm := st.q.reasm.filter fun e => decide (e.1 ≠ k) } } :
          IpEvolvedState).takenFor6 c₀ now (wire made.val) = st.takenFor6 c₀ now (wire p.val) :=
        takenFor6_same rfl rfl rfl rfl there now
      obtain ⟨a, s', es, st', run, post, same, routes, six, redirect, late⟩ :=
        smaller left clock fewer (cast := cast') nested.decoded nested.tail (by rw [taken]; exact nested.addressed)
      have props := decode_fragment_props h.config h.addresses4 h.addresses6 h.groups4 h.groups6 made header at_f
        nested.decoded nested.tail
      obtain ⟨es', turned⟩ := post.nested (k := k) (r := entry)
        (stx := { st with q := { st.q with
          reasm := st.q.reasm.filter (fun e => decide (e.1 ≠ k)) ++ [(k, entry)], held := some k } })
        { held := { state_eq := rfl, mem := List.mem_append_right _ List.mem_cons_self, rest := by simp
                    none_held := at_.inv.heldNone }
          same := rfl
          fits := by have := IpLayerExpire.reasm_length_le next.inv; rw [next.count, ← slots] at this; exact this }
        nested.completes ((fragment_short props.walk_eq).trans_lt (by decide))
      rw [taken] at turned
      exact ⟨a, s', _, st', nested.completed h.config at_.inv.memLaws clock run,
        .kept (.nil rfl) (List.forall_mem_nil _) kept turned, same, routes, six, redirect, .inr (late.elim (fun stays => stays.1.trans clock) id)⟩

/-- **`v6.gather`** on a fragment that the host takes in. -/
theorem RoutedAt.gather6 {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState}
    {cast : fictionet_interface_packets.LinkCast} {p : Slice U8} (at_ : RoutedAt mem c₀ h s st)
    (clock : h.routes6 = [] ∨ s.host.now = now) (later : s.host.now.val ≤ now.val) (again : callNow now = now) {header : fictionet_proto_ip.ipv6.Packet} {at_f : Usize}
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header))
    (tail : header.tail = .Fragment at_f)
    (addressed : Addressed6 (hostConfigTaking h.host (st.takenFor6 c₀ now (wire p.val))) (wire p.val)) :
    Gathers6 mem c₀ h now s st cast p header at_f := by
  have props := decode_fragment_props h.config h.addresses4 h.addresses6 h.groups4 h.groups6 p header at_f decode tail
  obtain ⟨whole, -, -, source, destination, -, -⟩ := decode6_readback p header decode
  have to_ : destination6 (wire p.val) = natBytes 16 header.destination.val := by
    rw [destination6_eq _ whole.1, destination]
  have long : 40 ≤ p.length := by simpa [wire_length] using whole.1
  obtain ⟨f, start, from_, data, reads⟩ := props.reads
  have piece := reads.piece long props.end_eq source destination
  by_cases why : data.length = 0 ∨ 128 < at_f.val ∨ s.reasm.data_max.val < start.val + data.length
  · exact at_.gather_unread clock cast to_ addressed props reads piece why
  obtain ⟨some_, near, room⟩ : 0 < data.length ∧ at_f.val ≤ 128 ∧ start.val + data.length ≤ s.reasm.data_max.val := by
    omega
  obtain ⟨s1, before, st1, tables, expire, first, quiet, at1, aged, native, ready, data_max, fewer, same, routes, six,
    redirect⟩ := at_.expires6 later again (key := gatherKey header f) rfl
  have taken : st1.takenFor6 c₀ now (wire p.val) = st.takenFor6 c₀ now (wire p.val) :=
    takenFor6_same (at1.host.trans at_.host.symm) (at1.anyIp.trans at_.anyIp.symm) (at1.routes6.trans at_.routes6.symm)
      six rfl now
  rw [← taken] at addressed
  have arrived := props.arrived (host := hostConfigTaking h.host (st1.takenFor6 c₀ now (wire p.val))) rfl long
    whole.2.1 addressed source destination reads some_ near
  have latest : (if now > s.host.now then now else s.host.now) = now := by
    split_ifs with after
    · rfl
    · exact UScalar.eq_of_val_eq (Nat.le_antisymm later (Nat.not_lt.mp after))
  obtain ⟨answer, r', keep, keeps⟩ := v6_keep_spec (cast := cast)
    (host := hostConfigTaking h.host (st1.takenFor6 c₀ now (wire p.val))) native.symm arrived
    (by rw [data_max]; exact room) data_max latest rfl expire ready
  obtain ⟨a, s', es, st', run, post, same', routes', six', redirect', late⟩ := at1.keeps6 again rfl aged to_ whole.1 addressed
    native (by rw [piece.bytes]; exact List.ne_nil_of_length_pos (by rw [wire_length]; exact some_)) near
    (by rw [piece.finish]; exact data_max ▸ room) keeps
    fun {_ _} at0 clock0 less {_ _ _ _} decode0 tail0 addressed0 =>
      at0.gather6 (.inr clock0) (le_of_eq (congrArg _ clock0)) again decode0 tail0 addressed0
  refine ⟨a, s', _, st', ?_, post.after first quiet taken, by rw [same', same], routes'.trans routes, six'.trans six,
    redirect'.trans redirect, .inr (late.elim (fun stays => stays.1) id)⟩
  unfold v6.gather
  rw [keep, bind_ok]
  cases answer <;> exact run
termination_by st.q.reasm.length
decreasing_by exact less.trans_le fewer

#print axioms RoutedAt.gather6

end IpLayerTop
