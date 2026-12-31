import IpLayer.Lemmas.V6.Icmp.EchoWhole6
import IpLayer.Lemmas.V6.Icmp.EchoLearn
import IpLayer.Lemmas.V6.Icmp.EchoPathMoves
import IpLayer.Lemmas.Arrive.HostMoves
import IpLayer.Lemmas.V6.Icmp.V6Echo
import IpLayer.Top.Join.RefusedOwedOnly
import IpLayer.Lemmas.EchoRoom

/-! # Answering an ICMPv6 Echo Request taken whole (`v6.echo_whole`)

This file: `V6EchoWholeAnswered`, `V6EchoWholePost`, `v6_echo_whole_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- The answer `act` to an ICMPv6 Echo Request taken whole, the frames `owe` it leaves owed, the
packets `fragmented` sent in fragments with it, and the state it leaves, by name. -/
structure V6EchoWholeAnswered
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64) (at_ : Usize) (d : Slice U8)
    (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (paths' : HostPaths) (act : Icmp6Action)
    (owe : List StackBoundary.Frame)
    (fragmented : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × Bytes)) : Prop where
  answer : Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now.val q.paths q.sent6 q.sent6Frag (room6 (hostOf c e4 e6 g4 g6) q)
            (wire d.val) at_.val act owe fragmented paths' true q.pmtu6Slots
              (heldSource := fun src => q.six.held.any (fun a => src == a.1))
  upward : (match act with
           | .toUpperLayer _ _ => RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire d.val) .none true
           | _ => True)
  inv : IpInv mem c e4 e6 g4 g6 { s with host := h' }
      { q with owed := q.owed ++ owe, sent6Frag := fragmented, paths := paths' }

/-- What `v6.echo_whole` gives for an ICMPv6 message the host answers itself:
the host `h'`, the PMTU records `paths'`, the messages `drops` that made room for an Echo Reply and
those still owed (`rest`), and either the answer with the state it leaves, or nothing sent because
the queue is still full and the message at its head fits its path at `now`. -/
structure V6EchoWholePost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64)
    (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize) (d : Slice U8)
    (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (paths' : HostPaths)
    (drops rest : List StackBoundary.Frame) : Prop where
  echo_whole_ok : v6.echo_whole mem s.host now h at_ d = ok h'
  core : AnswerCore6 s.host h'
  limit : h'.limit = s.host.limit
  stale : IpLayerFrontFitting.RoomMade (hostOf c e4 e6 g4 g6) now.val c.path_mtu_expiry_ms.2 q drops rest False
  outcome : ((∃ act owe fragmented,
          V6EchoWholeAnswered mem c e4 e6 g4 g6 s { q with owed := rest } now at_ d h' paths' act owe fragmented) ∨
       (q.ring ≤ ({ q with owed := rest } : Whole.State).messages ∧ paths' = q.paths ∧
          IpLayerFrontFitting.RoomMade (hostOf c e4 e6 g4 g6) now.val c.path_mtu_expiry_ms.2 q drops rest True ∧
          IpInv mem c e4 e6 g4 g6 { s with host := h' } { q with owed := rest }))

theorem v6_echo_whole_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (aged : q.aged = s.host.now.val) (clock : now.val = s.host.now.val)
    (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize) (d : Slice U8)
    (h40 : 40 ≤ d.length) (h40_at : 40 ≤ at_.val)
    (hle : at_.val ≤ h.end.val) (hend_le : h.end.val ≤ d.length) (hend32 : h.end.val ≤ U32.max)
    (hlim : h.end.val = limit6 (wire d.val))
    (hsrc : h.source.val = v6Src (wire d.val)) (hdst : h.destination.val = v6Dst (wire d.val))
    (haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire d.val))
    (hrec_or_ptb : RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire d.val) .none true ∨
      ∃ mtu q0, icmp6Meaning (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)) =
        some (.packetTooBig mtu q0) ∧ mtu.toNat < ipv6MinMtu) :
    ∃ h' paths' drops rest, V6EchoWholePost mem c e4 e6 g4 g6 s q now h at_ d h' paths' drops rest := by
  obtain ⟨om, hom_ok, hom_spec⟩ := v6_message_of_spec h at_ d h40 hle hend_le hsrc hdst hlim
  have hdisp := v6_echo_whole_reads mem s.host now hom_ok
  cases om with
  | none =>
    obtain ⟨err, herr⟩ := hom_spec
    have hans : Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now.val q.paths q.sent6 q.sent6Frag (room6 (hostOf c e4 e6 g4 g6) q)
        (wire d.val) at_.val .discard [] q.sent6Frag q.paths true q.pmtu6Slots
          (heldSource := fun src => q.six.held.any (fun a => src == a.1)) :=
      ⟨fun hno => absurd herr (hno err), fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
    exact ⟨s.host, q.paths, [], q.owed,
      { echo_whole_ok := hdisp
        core := hostSameCore_refl s.host
        limit := rfl
        stale := .nil
        outcome := Or.inl ⟨.discard, [], _,
            { answer := hans, upward := trivial, inv := by cases q; simpa using hinv }⟩ }⟩
  | some msg =>
    obtain ⟨hno_err, _, hmean⟩ := hom_spec
    by_cases asks : ∃ code echo, msg = .V6EchoRequest code echo
    case neg =>
      have inv := IpLayerTop.RoutedInv.of_ipInv hinv
      obtain ⟨out, paths, act, run, learned, answer, up, -⟩ :=
        unanswered_whole6 mem s.host now ⟨h40, h40_at, hle, hend_le, hend32, hlim, hsrc, hdst⟩ hom_ok asks
          hrec_or_ptb inv.unchanged6
          (inv.reports (UScalar.eq_of_val_eq clock) (aged.trans clock.symm) rfl rfl rfl hend_le hlim)
      refine ⟨out, paths, [], q.owed, run, learned.core, by rw [learned.1], .nil,
        Or.inl ⟨act, [], _, ⟨answer, ?_, by simpa using learned.inv hinv⟩⟩⟩
      cases act <;> first | trivial | exact up _ _ rfl
    obtain ⟨_, req, rfl⟩ := asks
    dsimp only at hmean hdisp
    obtain ⟨ring, drops, rest, room⟩ :=
      IpLayerFrontFitting.echo_room_spec mem c e4 e6 g4 g6 s q now hinv clock
    rw [room.run, bind_ok] at hdisp
    by_cases free : ring.len < ring.most
    swap
    · have still : q.ring ≤ ({ q with owed := rest } : Whole.State).messages :=
        Nat.le_of_not_lt (mt room.inv.room_iff.mp free)
      exact ⟨{ s.host with icmp := ring }, q.paths, drops, rest,
        { echo_whole_ok := by rw [hdisp, decide_eq_false free]; rfl
          core := hostSameCore_with_icmp s.host ring room.count room.most
          limit := rfl
          stale := room.stale.frame fun no => no.elim
          outcome := .inr ⟨still, rfl, room.stale.frame fun _ => still, room.inv⟩ }⟩
    rw [decide_eq_true free] at hdisp
    obtain ⟨h', hecho⟩ :=
      v6_echo_spec mem c e4 e6 g4 g6 { s with host := { s.host with icmp := ring } } { q with owed := rest }
        now room.inv (room.inv.room_iff.mpr free) aged clock h at_ req d h40 h40_at hle hend_le hend32 hlim hsrc hdst haddr
        hno_err hmean true
    obtain ⟨act, owe, fragmented, hanswered⟩ := hecho.answered
    refine ⟨h', q.paths, drops, rest,
      { echo_whole_ok := hdisp.trans hecho.echo_ok
        core := { hecho.core with
          icmp_count := hecho.core.icmp_count.trans room.count
          icmp_most := hecho.core.icmp_most.trans room.most
          pmtu6 := rfl
          has_pmtu6 := rfl }
        limit := hecho.limit
        stale := room.stale.frame fun no => no.elim
        outcome := .inl ⟨act, owe, fragmented, { answer := hanswered.answer, upward := ?_, inv := hanswered.inv }⟩ }⟩
    cases act with
    | toUpperLayer pr0 x0 => exact absurd rfl (hanswered.alone pr0 x0)
    | _ => trivial

end IpLayerV6

/-! ### What these calls may do to the host -/

namespace IpLayerMoves

open IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

theorem v6_echo_whole_moves {hd : fictionet_proto_ip.ipv6.Packet} {at_ : Usize} {p : Slice U8}
    (ran : v6.echo_whole mem h now hd at_ p = ok h') : HostMoves now h h' := by
  walk ran h'
  unfold v6.echo_whole
  answer_steps
  all_goals first
    | exact .refl _
    | exact echo_room_moves (by assumption)
    | exact fun _ ran => echo_path_moves ran
    | exact fun _ ran => .trans (echo_room_moves (by assumption)) (.of_owed (v6_echo_owed ..) ran)

end IpLayerMoves
