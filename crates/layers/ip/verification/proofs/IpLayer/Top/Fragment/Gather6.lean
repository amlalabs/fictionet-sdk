import IpLayer.Lemmas.ExpireKey
import IpLayer.Lemmas.Reassemble.Unplaced
import IpLayer.Lemmas.V6.Arrive.Places6
import IpLayer.Lemmas.V6.Arrive.V6NestedGather
import IpLayer.Lemmas.V6.Unplaced6
import IpLayer.Top.Fragment.Kept6
import IpLayer.Top.Fragment.Nested6
import IpLayer.Top.Fragment.Reassembled6
import IpLayer.Top.Fragment.Unread6

/-! # `v6.gather` on a host with any static routes

`RoutedAt.gather6`: a fragment that IP takes in does what the steps of `Fragment6` say. One that makes a datagram
whole may leave a fragment again, which goes to the table without that datagram's reassembly, so there are fewer. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV6 IpLayerReassemble IpLayerAcceptance.Runs IpLayerId4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines

set_option autoImplicit false
open scoped Classical

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState} {now : U64}

/-- After the steps `first`, which take nothing, the fragment does what it does from there. -/
theorem Fragment6.after {p : List UInt8} {group : Bool} {st1 st' : IpEvolvedState}
    {a : fictionet_core.layer.Arrival RfcFormIpReading.IpLayerUp fictionet_interface_packets.Taken}
    {s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {before es : List IpNativeRoutedEv}
    {i i1 : Whole.Ids4} (post : Fragment6 mem c₀ h now p group st1 i1 a s' es st') (first : ReasonedRun c₀ st i before st1 i1)
    (quiet : ∀ e ∈ before, Between now.val e) (taken : st1.takenFor6 c₀ now p = st.takenFor6 c₀ now p) :
    Fragment6 mem c₀ h now p group st i a s' (before ++ es) st' := by
  have all : ∀ {more}, (∀ e ∈ more, Between now.val e) → ∀ e ∈ before ++ more, Between now.val e :=
    fun each e inside => (List.mem_append.mp inside).elim (quiet e) (each e)
  cases post with
  | dropped then_ each kind drop left =>
    rw [taken] at drop ⊢
    rw [← List.append_assoc]
    exact .dropped (first.append then_) (all each) kind drop left
  | kept then_ each keep rest =>
    rw [taken] at keep rest ⊢
    rw [← List.append_assoc]
    exact .kept (first.append then_) (all each) keep rest

variable {cast : fictionet_interface_packets.LinkCast} {p : Slice U8} {position field : Nat} {tables : HostConfig}
  {answer : Option Usize} {r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- What becomes of the fragment that `v6.keep` read, when a fragment does as `Gathers6` says in a smaller table. -/
private theorem RoutedAt.keeps6 (at_ : RoutedAt mem c₀ h s st) (again : callNow now = now) (clock : s.host.now = now)
    (aged : st.q.aged = now.val) {destination : U128} (to_ : destination6 (wire p.val) = natBytes 16 destination.val)
    (long : 40 ≤ (wire p.val).length)
    (addressed : Addressed6 (hostConfigTaking h.host (st.takenFor6 c₀ now (wire p.val))) (wire p.val))
    (native : protocolConfig6 tables = protocolConfig6 h.host)
    (some_ : (piece6 (wire p.val) (limit6 (wire p.val)) position).bytes ≠ []) (near : position ≤ 128)
    (fits : (piece6 (wire p.val) (limit6 (wire p.val)) position).finish ≤ min s.reasm.data_max.val 65535)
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
      Fragment6 mem c₀ h now (wire p.val) (cast != .Unicast) st (hostIds s.host) a s' es st' ∧ Stays6 c₀ now s st s' es st' := by
  have room : room6 (hostConfigTaking h.host (st.takenFor6 c₀ now (wire p.val))) st.q =
      min s.reasm.data_max.val 65535 := by
    rw [room6, at_.inv.reassemblyData4]; rfl
  have slots := at_.inv.slotsFrozen
  have keep : ∀ {q1}, Whole.Step (hostConfigTaking h.host (st.takenFor6 c₀ now (wire p.val))) ipChoices st.q
        (.frag6 now.val (wire p.val) (cast != .Unicast) position field) q1 → q1.owed = st.q.owed →
      ReasonedStep c₀ st (routedEv (.frag6 now.val (wire p.val) (cast != .Unicast) position field) now
        (st.takenFor6 c₀ now (wire p.val)) none) { st with q := q1 } := fun step owed =>
    reasonedStep6 to_ aged (by not_sets_host) id rfl rfl (by rw [at_.host]; exact step) owed (by
      unfold Reasoned6
      simp only [routedEv_rule, routedEv_seen, at_.host]
      exact frag6_told step at_.inv.loopback some_ near (room ▸ fits))
  cases keeps with
  | waits step next open_ =>
    exact ⟨_, _, _, _, rfl, .kept .nil (List.forall_mem_nil _) (keep step rfl)
      ⟨[], [], _, _, rfl, .nil, List.forall_mem_nil _,
        .inl ⟨rfl, rfl, rfl, next.routed native at_ open_ (next.opened slots at_.inv.waits step), .refl _⟩⟩,
      rfl, rfl, rfl, rfl, .inr clock⟩
  | @ends _ k entry q1 rest keyed step stored unfit rest_eq sub dropped next =>
    have left : RoutedAt mem c₀ h { s with reasm := r' } { st with q := { st.q with reasm := rest } } :=
      next.routed native at_ (fun e inside => at_.unfinished e (sub e inside)) (next.ended sub at_.inv.waits)
    obtain ⟨table, held, rfl⟩ : ∃ table held, q1 = { st.q with reasm := table, held } := by
      refine ⟨q1.reasm, q1.held, ?_⟩
      cases q1
      simp only [Whole.State.mk.injEq] at dropped ⊢
      simp only [dropped, and_self]
    have same : ({ st with q := { st.q with reasm := table, held } } : IpEvolvedState).takenFor6 c₀ now (wire p.val) =
        st.takenFor6 c₀ now (wire p.val) := rfl
    have drop := reasonedStep6 (c₀ := c₀) (st := { st with q := { st.q with reasm := table, held } })
      (q := { st.q with reasm := rest }) to_ aged
      (ev := .dropReasm6 k) (by not_sets_host) id rfl rfl
      (StepDropReasm6Facts.step_of stored ⟨_, _, _, keyed⟩ (unfit.reason _ _ _)
        (by dsimp only at rest_eq ⊢; rw [← rest_eq]; exact dropped))
      (congrArg Whole.State.owed dropped).symm (by
        unfold Reasoned6
        rw [routedEv_rule]
        refine ⟨entry, stored, unfit.imp_right fun ⟨last, extra, past⟩ => .inl ?_⟩
        exact ⟨last, past.final_mem, past.final, extra, past.mem, past.past⟩)
    rw [same] at drop
    refine ⟨_, _, _, _, rfl, .kept .nil (List.forall_mem_nil _) (keep step rfl)
      ⟨[], _, _, _, rfl, .nil, List.forall_mem_nil _, .inr (.inl ⟨rfl, left, [], _, .dropReasm6 k, none, rfl, .nil,
        List.forall_mem_nil _, trivial, ?_, drop⟩)⟩,
      rfl, rfl, rfl, rfl, .inr clock⟩
    rw [(routedEv_shows _ _ _ _).2.2.1]; rfl
  | @whole _ i k entry entries octets keyed step stored rest_eq next finished fewer =>
    have kept := keep step rfl
    rcases at_.reassembled6 again clock aged next stored rest_eq finished long
        (fun _ _ _ same => (Key.v6.inj (keyed.symm.trans same)).2.1) addressed with
      ⟨a, s', es, st', run, last, same, routes, six, redirect, late⟩ |
      ⟨r_made, r_free, cast', made, header, at_f, nested, there, left⟩
    · exact ⟨a, s', _, st', v6_completed_once run, .kept .nil (List.forall_mem_nil _) kept
        ⟨[], es, _, _, rfl, .nil, List.forall_mem_nil _, last⟩, same, routes, six, redirect, .inr late⟩
    · have taken : ({ st with q := { st.q with reasm := st.q.reasm.filter fun e => decide (e.1 ≠ k) } } :
          IpEvolvedState).takenFor6 c₀ now (wire made.val) = st.takenFor6 c₀ now (wire p.val) :=
        takenFor6_same rfl rfl rfl rfl there now
      obtain ⟨a, s', es, st', run, post, same, routes, six, redirect, late⟩ :=
        smaller left clock fewer (cast := cast') nested.decoded nested.tail (by rw [taken]; exact nested.addressed)
      have props := decode_fragment_props h.config h.addresses4 h.addresses6 h.groups4 h.groups6 made header at_f
        nested.decoded nested.tail
      obtain ⟨es', turned⟩ := post.nested (k := k) (r := entry)
        (stx := { st with q := { st.q with reasm := st.q.keep k entry, held := some k } })
        { held := { state_eq := rfl, mem := stored, rest := rest_eq
                    none_held := at_.inv.heldNone }
          same := rfl
          fits := by have := IpLayerExpire.reasm_length_le next.inv; rw [next.count, ← slots] at this; exact this }
        nested.completes ((fragment_short props.walk_eq).trans_lt (by decide))
      rw [taken] at turned
      exact ⟨a, s', _, st', nested.completed h.config at_.inv.memLaws clock run,
        .kept .nil (List.forall_mem_nil _) kept turned, same, routes, six, redirect,
        .inr (late.elim (fun stays => stays.1.trans clock) id)⟩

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
  have latest : (if now > s.host.now then now else s.host.now) = now := by
    split_ifs with after
    · rfl
    · exact UScalar.eq_of_val_eq (Nat.le_antisymm later (Nat.not_lt.mp after))
  obtain ⟨s1, _, _, expire, ended⟩ := expire_key_routed at_ (key := gatherKey header f) rfl later (by
    have := congrArg UScalar.val again; rw [callNow_val] at this; scalar_tac)
  have inv := ended.at_.inv
  obtain ⟨_, table⟩ := inv.reasm
  obtain ⟨none_, asked, unplaced⟩ := unplaced_spec table inv.holdNone inv.messages inv.ringFrozen inv.slotsFrozen
    (key := gatherKey header f) rfl
  cases none_ with
  | true =>
    exact at_.gather_unplaced clock latest cast to_ props reads piece some_ near room expire ended asked (unplaced.mp rfl)
  | false =>
  obtain ⟨before, st1, tables, first, quiet, at1, aged, native, ready, data_max, fewer, same, routes, six, redirect⟩ :=
    at_.expires6 later again ended fun full => Bool.false_ne_true (unplaced.mpr full)
  have taken : st1.takenFor6 c₀ now (wire p.val) = st.takenFor6 c₀ now (wire p.val) :=
    takenFor6_same (at1.host.trans at_.host.symm) (at1.anyIp.trans at_.anyIp.symm) (at1.routes6.trans at_.routes6.symm)
      six rfl now
  rw [← taken] at addressed
  have arrived := props.arrived (host := hostConfigTaking h.host (st1.takenFor6 c₀ now (wire p.val))) rfl long
    whole.2.1 addressed source destination reads some_ near
  obtain ⟨answer, r', keep, keeps⟩ := v6_keep_spec (cast := cast)
    (host := hostConfigTaking h.host (st1.takenFor6 c₀ now (wire p.val))) native.symm arrived
    (by rw [data_max]; exact room) data_max latest rfl expire asked ready
  obtain ⟨a, s', es, st', run, post, same', routes', six', redirect', late⟩ := at1.keeps6 again rfl aged to_ whole.1 addressed
    native (by rw [piece.bytes]; exact List.ne_nil_of_length_pos (by rw [wire_length]; exact some_)) near
    (le_min (by rw [piece.finish]; exact data_max ▸ room) ((Nat.le_add_left _ _).trans props.queueable.2.1)) keeps
    fun {_ _} at0 clock0 less {_ _ _ _} decode0 tail0 addressed0 =>
      at0.gather6 (.inr clock0) (le_of_eq (congrArg _ clock0)) again decode0 tail0 addressed0
  refine ⟨a, s', _, st', ?_, post.after first quiet taken, by rw [same', same], routes'.trans routes, six'.trans six,
    redirect'.trans redirect, .inr (late.elim (fun stays => stays.1) id)⟩
  unfold v6.gather
  rw [keep, bind_ok]
  cases answer <;> exact run
termination_by st.q.reasm.length
decreasing_by exact less.trans_le fewer

end IpLayerTop
