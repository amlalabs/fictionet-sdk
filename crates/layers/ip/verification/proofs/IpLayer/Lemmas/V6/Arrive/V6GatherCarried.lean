import IpLayer.Lemmas.ExpireKey
import IpLayer.Lemmas.Reassemble.Unplaced
import IpLayer.Lemmas.V6.Arrive.Arrived6
import IpLayer.Lemmas.V6.Arrive.Keep6
import IpLayer.Lemmas.V6.Arrive.Places6
import IpLayer.Lemmas.V6.Arrive.V6GatherFinish

/-! # `v6.gather`

`v6_gather_carried_spec`: the expiry before a fragment, `v6.keep`, and what becomes of a datagram that is whole. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
  {g4 : List U32} {g6 : List U128} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}

/-- The host as the rules have it, with the table that `v6.keep` leaves. -/
theorem Next6.ipInv {r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {entries : List (Key × Reassembly)}
    (next : Next6 mem (hostOf c e4 e6 g4 g6) s.reasm q.reasm r' entries) (inv : IpInv mem c e4 e6 g4 g6 s q)
    (places : Whole.State.taken { q with reasm := entries } ≤ q.slots) :
    IpInv mem c e4 e6 g4 g6 { s with reasm := r' } { q with reasm := entries } :=
  IpInvFrame.inv_frame inv [.reasmMemory, .reasmSlots, .reasmEarliest] [.reasm]
    (by ip_frame_same [next.count, next.data_max, next.none_held.trans (next.count.trans inv.holdNone.symm)])
    (by ip_frame_same)
    (by
      ip_frame_rest
      case reasm => exact next.inv
      case waits => exact places
      case reasmV4Ok =>
        intro k r member four
        rcases next.added _ member with old | ⟨_, _, _, six⟩
        · exact inv.reasmV4Ok k r old four
        · obtain ⟨_, _, _, _, four⟩ := four
          cases (show k = _ from six).symm.trans four
      case sound => exact fun k r member => next.sound _ member
      case v4Live =>
        intro source destination protocol ident r member
        rcases next.added _ member with old | ⟨_, _, _, six⟩
        · exact inv.v4Live source destination protocol ident r old
        · cases six)

/-- What becomes of the fragment that `v6.keep` took, at a host whose table is full or no more. -/
private theorem Keeps6.settles {p : Slice U8} {group : Bool} {position field : Nat} {answer : Option Usize}
    {r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {live : Prop} {n : Nat}
    (keeps : Keeps6 mem (hostOf c e4 e6 g4 g6) (hostOf c e4 e6 g4 g6) q s.host.now.val (wire p.val) group position field
      s.reasm answer r')
    (inv : IpInv mem c e4 e6 g4 g6 s q) (now_lt : s.host.now.val < U64.max)
    (unfinished : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z) (addressed : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val))
    (smaller : GathersBelow mem c e4 e6 g4 g6 live n) (most : q.reasm.length ≤ n) :
    ∃ a s', (match answer with
        | none => ok (.Done, { s with reasm := r' })
        | some i => v6.completed mem { s with reasm := r' } s.host.now i) = ok (a, s') ∧
      s'.host.now = s.host.now ∧ ∃ q1, Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
          (.frag6 s.host.now.val (wire p.val) group position field) q1 ∧
        Settles6 mem c e4 e6 g4 g6 s.host.now.val (ReasmV6Carried (hostOf c e4 e6 g4 g6) live)
          (V6HeldCarried mem c e4 e6 g4 g6 live) q q1 (IpLayerId4.hostIds s.host) a s' := by
  cases keeps with
  | waits step next open_ =>
    exact ⟨_, _, rfl, rfl, _, step, .waits (next.ipInv inv (next.opened inv.slotsFrozen inv.waits step)) ⟨next.stored, fun _ => next.stored⟩ rfl⟩
  | ends keyed step stored unfit rest_eq sub dropped next =>
    have six : ∃ s d i, _ = Key.v6 s d i := ⟨_, _, _, keyed⟩
    exact ⟨_, _, rfl, rfl, _, step, .silent (s' := { s with reasm := r' }) ⟨[], _, .dropReasm6 _, _,
      AgedRun6.nil (IpLayerFrontFitting.not_ringRefuses_drop6 stored six (unfit.reason _ _)),
      { step := StepDropReasm6Facts.step_of (mem := stored) (key_v6 := six) (state_eq := rest_eq ▸ dropped)
          (reason := unfit.reason _ _ _)
        below := rfl, above := rfl, up := rfl, down := rfl, time := .inl rfl, inv := next.ipInv inv (next.ended sub inv.waits)
        table := ⟨next.stored, fun _ => next.stored⟩, sent4_eq := rfl }⟩⟩
  | @whole _ i k entry slots octets keyed step stored rest_eq next finished fewer =>
    obtain ⟨within, gathers, version, matches_, known, z, done, bytes⟩ := finished.slot
    have kept := next.ipInv inv (next.opened inv.slotsFrozen inv.waits step)
    have carried : ReasmV6Carried (hostOf c e4 e6 g4 g6) live (q.keep k entry) :=
      ⟨next.stored, fun _ => next.stored⟩
    rcases v6_reassembled_static_spec mem c e4 e6 g4 g6 { s with reasm := r' } _ kept
        (protocolConfig6 (hostOf c e4 e6 g4 g6)) carried.1 s.host.now rfl i finished.inside slots octets
        finished.slices.slots_ref finished.slices.memory_ref within gathers version k entry z stored matches_ known done
        bytes (wire p.val) addressed fun _ _ _ same => (Key.v6.inj (keyed.symm.trans same)).2.1 with
      ⟨a, s', post⟩ | ⟨r_made, r_free, cast, made, h, at_f, nested⟩
    · refine ⟨a, s', v6_completed_once post.reassembled_ok, post.core.now_eq, _, step, ?_⟩
      rw [← IpLayerId4.hostIds_same (host := s.host) (host' := s'.host) post.core.ident4 post.core.now_eq]
      rcases post.outcome with ⟨rfl, ⟨data⟩⟩ | ⟨rfl, ag, qa, ev, q2, aged, silent⟩
      · exact .held ⟨data, fun input => reasmV6Inv_filter (carried.2 input) _⟩ rfl
      · have no_fragment : ∀ t p group position field, ev ≠ .frag6 t p group position field := by
          rintro t p group position field rfl
          exact absurd silent.below (List.cons_ne_nil _ _)
        exact .silent ⟨ag, qa, ev, q2, aged, { silent with
          table := ⟨silent.table, fun input => reasmV6Entries_of_step silent.step no_fragment silent.not_kept
            (by rw [aged.reasm_eq]; exact carried.2 input)⟩ }⟩
    · obtain ⟨a, s', ran, clock, settled⟩ := nested.settles smaller stored kept
        (by dsimp only; rw [rest_eq]; omega) (reasmV6Carried_filter carried _)
        (by dsimp only; rw [rest_eq]; exact fun e inside => unfinished e (List.mem_filter.mp inside).1) rfl now_lt
        (before := q) rfl
      exact ⟨a, s', ran, clock, _, step, settled⟩

/-- `v6_gather_carried_spec`, when it holds with fewer reassemblies: a packet put together that is a fragment itself
goes to a table without its own. -/
private theorem gather_of_smaller {live : Prop} (inv : IpInv mem c e4 e6 g4 g6 s q)
    (carried : ReasmV6Carried (hostOf c e4 e6 g4 g6) live q.reasm) (unfinished : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    {now : U64} (now_lt : max now.val s.host.now.val < U64.max) (cast : fictionet_interface_packets.LinkCast) {p : Slice U8}
    {h : fictionet_proto_ip.ipv6.Packet} {at_f : Usize}
    (decoded : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok h))
    (tail : h.tail = .Fragment at_f) (smaller : GathersBelow mem c e4 e6 g4 g6 live q.reasm.length) (long : 40 ≤ p.length)
    (version : v6Version (wire p.val) = 6) (addressed : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val))
    (source : h.source.val = v6Src (wire p.val)) (destination : h.destination.val = v6Dst (wire p.val)) :
    ∃ a s', V6GatherCarriedPost mem c e4 e6 g4 g6 s q live now (max now.val s.host.now.val) cast p h at_f a s' := by
  have props := decode_fragment_props c e4 e6 g4 g6 p h at_f decoded tail
  obtain ⟨f, start, from_, data, reads⟩ := props.reads
  have piece := reads.piece long props.end_eq source destination
  by_cases why : data.length = 0 ∨ 128 < at_f.val ∨ s.reasm.data_max.val < start.val + data.length
  · exact ⟨.Done, s,
      { gather_ok := v6_gather_dropped now reads why
        arrival := ⟨s, q, [],
          { pre_ok := .refl .., inv, table := carried, sent4_eq := rfl
            body := .inl ⟨rfl, rfl, recv6_silent
              (fun _ _ accepted => by have := accepted.2.2; rw [props.walk_eq] at this; cases this)
              fun position fragment => by
                obtain ⟨_, walk⟩ := fragment.2.2.1
                obtain rfl : at_f.val = position := by rw [props.walk_eq] at walk; injection walk
                exact fragDrop6_of_read props.at_ge_40 inv.dataRoom.2 piece.start_eq
                  ((congrArg List.length piece.bytes).trans (wire_length data.val)) why⟩ }⟩ }⟩
  obtain ⟨some_, near, room⟩ : 0 < data.length ∧ at_f.val ≤ 128 ∧ start.val + data.length ≤ s.reasm.data_max.val := by
    omega
  have arrived := props.arrived rfl long version addressed source destination reads some_ near
  obtain ⟨eff, clock⟩ : ∃ eff, (if now > s.host.now then now else s.host.now) = eff := ⟨_, rfl⟩
  have eff_val : max now.val s.host.now.val = eff.val := by rw [← clock]; split_ifs <;> scalar_tac
  rw [eff_val] at now_lt ⊢
  obtain ⟨s1, q1, pre, expired⟩ := IpLayerExpire.expire_key_spec mem c e4 e6 g4 g6 s q inv carried.1 unfinished
    (gatherKey h f) rfl eff (by omega) now_lt
  have inv1 := expired.inv
  have open_ : ∀ e ∈ q1.reasm, ¬ ∃ n z, Finished e.2 n z := fun e member =>
    unfinished e (expired.arrival_pre.reasm_sub e member)
  obtain ⟨none_, asked, unplaced⟩ := unplaced_spec inv1.reasm inv1.holdNone inv1.messages inv1.ringFrozen inv1.slotsFrozen
    (key := gatherKey h f) rfl
  rw [arrived.piece.key_eq] at unplaced
  cases none_ with
  | true =>
    refine ⟨.Done, s1,
      { gather_ok := ?_
        arrival := ⟨s1, q1, pre,
          { pre_ok := expired.arrival_pre, inv := inv1, table := ⟨expired.inv6, fun _ => expired.inv6⟩
            sent4_eq := expired.sent4
            body := .inl ⟨rfl, rfl, recv6_silent
              (fun _ _ accepted => by have := accepted.2.2; rw [props.walk_eq] at this; cases this)
              fun position fragment => by
                obtain ⟨_, walk⟩ := fragment.2.2.1
                obtain rfl : at_f.val = position := by rw [props.walk_eq] at walk; injection walk
                exact .inr (.inr (.inr (.inr (unplaced.mp rfl))))⟩ }⟩ }⟩
    unfold v6.gather
    rw [v6_keep_unplaced reads some_ near room clock expired.run asked, bind_ok]; rfl
  | false =>
  have ready : Ready6 mem (hostOf c e4 e6 g4 g6) q1 eff.val s1.reasm (keyOf (gatherKey h f)) :=
    { table := ⟨inv1.reasm, inv1.holdNone, expired.inv6, fun e member => inv1.sound e.1 e.2 member⟩
      free := inv1.heldNone, unfinished := open_, slots := inv1.slotsFrozen, unexpired := expired.unexpired
      placed := by rw [arrived.piece.key_eq]; exact fun full => Bool.false_ne_true (unplaced.mpr full)
      none_due := fun absent full => IpLayerExpire.full_none_due inv.reasm expired.arrival_pre.reasm_sub inv1.reasm.pairwise
        expired.none_due absent (by rw [← expired.count, ← inv1.slotsFrozen]; exact full) }
  obtain ⟨answer, r', keep, keeps⟩ := v6_keep_spec (cast := cast) rfl arrived (by rw [expired.data_max]; exact room)
    expired.data_max clock rfl expired.run asked ready
  have inv2 := ipInv_with_now inv1 eff expired.now_le now_lt
  obtain ⟨a, s', ran, becomes⟩ := keeps.settles (s := { s1 with host := { s1.host with now := eff } }) inv2 now_lt open_
    addressed smaller (List.Subperm.length_le (List.subperm_of_subset
      (inv1.reasm.pairwise.imp fun apart same => apart (congrArg Prod.fst same)) expired.arrival_pre.reasm_sub))
  refine ⟨a, s',
    { gather_ok := ?_
      arrival := ⟨s1, q1, pre,
        { pre_ok := expired.arrival_pre, inv := inv1, table := ⟨expired.inv6, fun _ => expired.inv6⟩
          sent4_eq := expired.sent4, body := ?_ }⟩ }⟩
  · unfold v6.gather
    rw [keep, bind_ok]
    cases answer <;> exact ran
  · rw [clock]
    obtain ⟨at_, q2, step, settled⟩ := becomes
    exact .inr
      ⟨congrArg UScalar.val at_, q2, _, step, IpLayerId4.hostIds_idle (host' := { s1.host with now := eff }) rfl expired.now_le,
      settled⟩

/-- **Specification of `v6.gather`** on a decoded IPv6 fragment (`h.tail = .Fragment at_f`): the fragment is
dropped, or `Ip::expire_key` first ends the expired reassemblies it must, and then
`FragBody6`. -/
theorem v6_gather_carried_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (live : Prop) (hinv6 : ReasmV6Carried (hostOf c e4 e6 g4 g6) live q.reasm)
    (hunf : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (now : U64) (t : Nat) (ht : t = max now.val s.host.now.val) (ht_lt : t < U64.max)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv6.Packet) (at_f : Usize)
    (hdec : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok h))
    (htail : h.tail = .Fragment at_f)
    (h40 : 40 ≤ p.length) (hv6 : v6Version (wire p.val) = 6)
    (haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val))
    (hsrc : h.source.val = v6Src (wire p.val)) (hdst : h.destination.val = v6Dst (wire p.val)) :
    ∃ a s', V6GatherCarriedPost mem c e4 e6 g4 g6 s q live now t cast p h at_f a s' := by
  have below : ∀ n, GathersBelow mem c e4 e6 g4 g6 live n := by
    intro n
    induction n with
    | zero => exact fun _ _ none_ => absurd none_ (Nat.not_lt_zero _)
    | succ n smaller =>
      intro s q few inv table unfinished now t clock below cast p h at_f decoded tail long version addressed source dest
      subst clock
      exact gather_of_smaller inv table unfinished below cast decoded tail (fun s q fewer => smaller s q (by omega)) long
        version addressed source dest
  exact below _ s q (Nat.lt_succ_self _) hinv hinv6 hunf now t ht ht_lt cast p h at_f hdec htail h40 hv6 haddr hsrc hdst

end IpLayerV6
