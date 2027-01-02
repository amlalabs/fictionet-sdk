import IpLayer.Lemmas.V6.Icmp.V6AsksEcho
import IpLayer.Lemmas.V6.Icmp.V6Told
import IpLayer.Lemmas.V6.Icmp.EchoLearn
import IpLayer.Lemmas.V6.Icmp.EchoPathMoves
import IpLayer.Effect.Constants
import IpLayer.Lemmas.Arrive.HostMoves
import IpLayer.Lemmas.V6.Icmp.V6Echo

/-! # IPv6 ICMPv6 handling (`v6.icmp`)

This file: `V6IcmpOut`, `v6_icmp_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- What `v6.icmp` gives for an ICMPv6 message: the arrival `a`, the host `h'`,
the `icmp6` event's output `out`, action `act` and errors owed `owe`, and the
state `q'` it steps to. -/
structure V6IcmpOut
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8) : Type where
  a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken
  h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
  out : Upward
  act : Icmp6Action
  owe : List StackBoundary.Frame
  q' : Whole.State
  icmp_ok : v6.icmp mem s.host now false p = ok (a, h')
  step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
        (.icmp6 now.val (wire p.val) (link != .Unicast) out act owe) q'
  /-- What goes up is the event's output. The match does not generalize over
  `icmp_ok`. -/
  arrival_out : (match (generalizing := false) a with
       | .Done => out = .none
       | .Up u => ReadUp6 u (.upward out)
       | .Held | .Refused _ => False)
  inv : IpInv mem c e4 e6 g4 g6 { s with host := h' } q'
  core : AnswerCore6 mem s.host h'
  limit : h'.limit = s.host.limit

theorem v6_icmp_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (aged : q.aged = s.host.now.val) (clock : now.val = s.host.now.val)
    (hroom : v6.asks_echo h at_ p = ok true → IpLayerTop.ReplyRoom6 mem s q (wire p.val) at_.val)
    (hdec : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok h))
    (htail : h.tail = .Upper 58#u8 at_)
    (haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val))
    (hacc : Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) 58 at_.val)
    (h40 : 40 ≤ p.length) (hv6 : v6Version (wire p.val) = 6)
    (h40_at : 40 ≤ at_.val)
    (hle : at_.val ≤ h.end.val) (hend_le : h.end.val ≤ p.length) (hend32 : h.end.val ≤ U32.max)
    (hlim : h.end.val = limit6 (wire p.val))
    (hsrc : h.source.val = v6Src (wire p.val)) (hdst : h.destination.val = v6Dst (wire p.val)) :
    Nonempty (V6IcmpOut mem c e4 e6 g4 g6 s q now link p) := by
  let m := slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val)
  have message : Message6 p h at_ :=
    ⟨⟨h40, h40_at, hle, hend_le, hend32, hlim, hsrc, hdst⟩, hdec, htail, hv6⟩
  by_cases asks : ∃ code echo, v6.message_of h at_ p = ok (some (.V6EchoRequest code echo))
  case neg =>
    have inv := IpLayerTop.RoutedInv.of_ipInv hinv
    obtain ⟨a, out, act, after, paths, run, learned, step, up⟩ :=
      v6_icmp_told mem (fun _ => rfl) s.host q now (link != .Unicast) message hacc
        (.inr fun code echo read => asks ⟨code, echo, read⟩) inv.unchanged6
        (inv.reports (UScalar.eq_of_val_eq clock) (aged.trans clock.symm) rfl rfl rfl hend_le hlim)
    exact ⟨⟨a, after, out, act, [], { q with paths }, run, step, up, learned.inv hinv, learned.core,
      by rw [learned.1]⟩⟩
  obtain ⟨code, req, read⟩ := asks
  obtain ⟨om, hom_ok, hom_spec⟩ := v6_message_of_spec h at_ p h40 hle hend_le hsrc hdst hlim
  cases Library.ok_inj (read.symm.trans hom_ok)
  obtain ⟨hno_err, -, hmean⟩ := hom_spec
  have hdisp := v6_icmp_reads mem s.host now false message read
  dsimp only at hmean hdisp
  have ht128 : icmpType m = 128 := (type_of_meaning hmean).1
  have hb : byteAt (wire p.val) at_.val = 128 := by
    have h := ht128
    simp only [icmpType, byteAt, m, slice] at h
    by_cases hz : limit6 (wire p.val) - at_.val = 0
    · rw [hz] at h; simp at h
    · simpa [byteAt, List.getElem?_take, hz, Nat.pos_of_ne_zero hz] using h
  have room := hroom (v6_asks_echo_true h40 hle hend_le hsrc hdst hlim hb hno_err)
  obtain ⟨h', hecho⟩ :=
    v6_echo_spec mem c e4 e6 g4 g6 s q now hinv aged clock h at_ req p room h40 h40_at hle hend_le hend32
      hlim hsrc hdst haddr hno_err hmean (hasFragmentHeader6 (wire p.val))
  have hecho_ok := hecho.echo_ok
  have hcore' := hecho.core
  have hlim' := hecho.limit
  obtain ⟨act, owe, fragmented, hanswered⟩ := hecho.answered
  have hans := hanswered.answer
  have hinv' := hanswered.inv
  have hicmp_ok : v6.icmp mem s.host now false p = ok (.Done, h') := by
    rw [hdisp]; exact v6_step_bind hecho_ok rfl
  have hnot_up : (match act with | .toUpperLayer _ _ => RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire p.val) .none | _ => True) := by
    cases act with | toUpperLayer pr msg => exact absurd rfl (hanswered.alone pr msg) | _ => trivial
  have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
      (.icmp6 now.val (wire p.val) (link != .Unicast) .none act owe)
      { q with owed := q.owed ++ owe, sent6Frag := fragmented } :=
    ⟨by cases act with | toUpperLayer _ _ => exact hnot_up | _ => rfl,
      at_.val, q.paths, fragmented, hacc, hans, rfl⟩
  exact ⟨
    { a := .Done
      h' := h'
      out := .none
      act := act
      owe := owe
      q' := { q with owed := q.owed ++ owe, sent6Frag := fragmented }
      icmp_ok := hicmp_ok
      step := hstep
      arrival_out := rfl
      inv := hinv'
      core := { hcore' with pmtu6 := rfl, has_pmtu6 := rfl }
      limit := hlim' }⟩

end IpLayerV6

/-! ### What these calls may do to the host -/

namespace IpLayerMoves

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

theorem v6_icmp_moves {t : U64} {fragments : Bool} {d : Slice U8} {out}
    (ran : v6.icmp mem h t fragments d = ok out) : HostMoves now h out.2 := by
  walk ran out
  unfold v6.icmp
  answer_steps
  all_goals first
    | exact .refl _
    | exact echo_path_moves (by assumption)
    | exact .of_owed (v6_echo_owed ..) (by assumption)

end IpLayerMoves
