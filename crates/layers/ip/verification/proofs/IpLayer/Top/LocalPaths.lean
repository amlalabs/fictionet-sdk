import IpLayer.Lemmas.V6.Arrive.V6Deliver
import IpLayer.Lemmas.V6.Icmp.ReplyQuote
import IpLayer.Lemmas.V4.Deliver.V4Deliver
import IpLayer.Lemmas.FitsPath6
import FictionetLayerIp.Groups.Host_arrive_local

/-! # Turning a packet back inside the host

A Packet Too Big about an Echo Reply stays at IP. Any packet handed
up by the local arrival therefore leaves the IPv6 path table alone, and so does any IPv4 packet. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerFrontFitting IpLayerMoves IpLayerWire IpLayerV6
open Machines
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

/-- The two readings of the quote agree on its protocol. -/
private theorem no_reply {q : Slice U8} {f : fictionet_proto_ip.ipv6.Fixed} {pr : U8} {pos : Usize}
    (fixed : fictionet_proto_ip.ipv6.fixed q = ok (some f))
    (upper : fictionet_proto_ip.ipv6.upper q f.next_header v6.HEADER = ok (some (pr, pos)))
    (other : pr ≠ v6.ICMP6) : v6.quotes_reply q f = ok false := by
  obtain ⟨_, read, fields⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C q)
  rw [fixed] at read
  cases Library.ok_inj read
  have hdr : Ipv6FixedFields (wire q.val) f := .of fields
  rw [quotes_reply q f hdr.version_6 hdr.payload_length_eq hdr.next_header_eq]
  obtain ⟨_, call, walked⟩ := ok_of_spec (Ipv6Upper.ipv6_upper q f.next_header v6.HEADER (q.length + 1) (by omega))
  rw [upper] at call
  cases Library.ok_inj call
  have chain : chainUpperAt (v6NextHeader (wire q.val)) 40 ((wire q.val).drop 40) = some (pr.val, pos.val) := by
    rw [← quotedUpper_eq_chainUpperAt (wire q.val) (q.length + 1) _ _ (by rw [wire_length]; have : q.val.length = q.length := rfl; omega) hdr.len_ge_40,
      ← hdr.next_header_eq]
    rw [v6_header_eq] at walked
    exact walked.symm
  congr 1
  apply Bool.eq_false_iff.mpr
  intro reply
  have protocol := reply_protocol reply
  unfold deliveredQuotedProtocol6 at protocol
  rw [ite_eq_right (by have := hdr.len_ge_40; have := hdr.version_6; grind), chain] at protocol
  simp at protocol
  exact other (UScalar.eq_of_val_eq (by rw [IpEffect.v6_ICMP6_eq]; exact protocol.2))

private theorem quoted_paths {header at_ fragments d mtu up}
    (quoted : v6.quoted header at_ fragments d = ok (some up))
    (ran : v6.echo_path mem h now header at_ d mtu = ok h') : h' = h := by
  unfold v6.quoted at quoted
  obtain ⟨_, _, quoted⟩ := Library.bind_ok_inv quoted
  split at quoted
  · cases Library.ok_inj quoted
  obtain ⟨_, add, quoted⟩ := Library.bind_ok_inv quoted
  obtain ⟨_, take, quoted⟩ := Library.bind_ok_inv quoted
  obtain ⟨_, fixed, quoted⟩ := Library.bind_ok_inv quoted
  split at quoted
  · cases Library.ok_inj quoted
  obtain ⟨_, upper, quoted⟩ := Library.bind_ok_inv quoted
  split at quoted
  · cases Library.ok_inj quoted
  rename_i pair
  obtain ⟨pr, pos⟩ := pair
  have other : pr ≠ v6.ICMP6 := by
    intro eq
    subst pr
    simp at quoted
  unfold v6.echo_path at ran
  rw [add, bind_ok, take, bind_ok, fixed, bind_ok] at ran
  simp only [no_reply fixed upper other, bind_ok, Bool.false_eq_true, ↓reduceIte] at ran
  exact (Library.ok_inj ran).symm

theorem tick_paths6 {t : U64} (ran : Host.tick mem h now = ok (t, h')) : paths6 h' = paths6 h := by
  unfold Host.tick at ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  split at ran <;> cases (Library.ok_pair_inj ran).2 <;> rfl

private theorem now_paths (ran : Host.set_now mem h now = ok h') : paths6 h' = paths6 h := by
  unfold Host.set_now at ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, _⟩, -, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  split at ran <;> cases Library.ok_inj ran <;> rfl

private theorem set_paths {c : Bool} (ran : (if c then Host.set_now mem h now else ok h) = ok h') :
    paths6 h' = paths6 h := by
  split at ran
  · exact now_paths ran
  · cases Library.ok_inj ran; rfl

private theorem settle_paths (ran : Host.settle_owed mem h now = ok h') : paths6 h' = paths6 h := by
  unfold Host.settle_owed at ran
  obtain ⟨⟨_, _⟩, paths, rest⟩ := Library.bind_ok_inv ran
  obtain rfl := show h.path_mtu_entries = _ by split at paths <;> exact (Library.ok_pair_inj paths).1
  simp only [uncurry_apply_pair] at rest
  clear ran
  walk rest h'
  answer_steps
  all_goals first | rfl | (rename_i tick; have kept := tick_paths6 tick; exact kept)

private theorem answer_room_paths {room : Bool} {len : Usize} (ran : Host.room_for_answer mem h now len = ok (room, h')) :
    paths6 h' = paths6 h := by
  rw [IpEffect.room_for_answer_eq] at ran
  obtain ⟨⟨place, placed⟩, run, ran⟩ := Library.bind_ok_inv ran
  have same : paths6 h' = paths6 placed := by
    cases place
    · cases (Library.ok_pair_inj ran).2; rfl
    · obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
      cases (Library.ok_pair_inj ran).2; rfl
  refine same.trans ?_
  rw [IpEffect.place_for_answer_eq] at run
  obtain ⟨settled, run, done⟩ := Library.bind_ok_inv run
  cases (Library.ok_pair_inj done).2
  split at run
  · exact settle_paths run
  · cases Library.ok_inj run; rfl

private theorem icmp6_paths {p fragments out} (ran : v6.icmp mem h now fragments p = ok out) :
    out.1 ≠ .Done → paths6 out.2 = paths6 h := by
  walk ran out
  unfold v6.icmp
  answer_steps
  all_goals first
    | exact fun _ => rfl
    | exact fun notDone => absurd rfl notDone
    | exact fun _ => congrArg paths6 (quoted_paths (by assumption) (by assumption))

private theorem echo4_paths {hd request p} (ran : v4.echo mem h hd request p = ok h') : paths6 h' = paths6 h := by
  have frame := v4_echo_owed mem h hd request p
  rw [ran, bind_ok, ok.injEq] at frame
  rw [frame]
  rfl

private theorem redirect_paths {sender message} (ran : v4.handle_redirect mem h sender message = ok h') :
    paths6 h' = paths6 h := by
  walk ran h'
  unfold v4.handle_redirect
  answer_steps
  all_goals rfl

private theorem icmp4_paths {arrived p out} (ran : v4.icmp mem h now arrived p = ok out) : paths6 out.2 = paths6 h := by
  walk ran out
  unfold v4.icmp
  answer_steps
  all_goals first
    | rfl
    | exact tick_paths6 (by assumption)
    | exact answer_room_paths (by assumption)
    | exact (now_paths (by assumption)).trans (tick_paths6 (by assumption))
    | exact (set_paths (by assumption)).trans (tick_paths6 (by assumption))
    | exact (redirect_paths (by assumption)).trans ((set_paths (by assumption)).trans (tick_paths6 (by assumption)))
    | exact (echo4_paths (by assumption)).trans ((set_paths (by assumption)).trans
        ((tick_paths6 (by assumption)).trans (answer_room_paths (by assumption))))

private theorem deliver6_paths {header link fragments p out}
    (ran : v6.deliver mem h now header link fragments p = ok out) :
    out.1 ≠ .Done → paths6 out.2 = paths6 h := by
  walk ran out
  unfold v6.deliver
  answer_steps
  all_goals first
    | exact fun _ => rfl
    | exact fun notDone => absurd rfl notDone
    | (intro _ ran up
       refine (icmp6_paths ran up).trans ((tick_paths6 (by assumption)).trans ?_)
       first | rfl | exact answer_room_paths (by assumption))

private theorem deliver4_paths {header arrived p out}
    (ran : v4.deliver mem h now header arrived p = ok out) : paths6 out.2 = paths6 h := by
  walk ran out
  unfold v4.deliver
  answer_steps
  · exact fun _ ran => icmp4_paths ran
  · rfl

private theorem local4_paths {p out} (ran : v4.arrive_local mem h now p = ok out) : paths6 out.2 = paths6 h := by
  walk ran out
  unfold v4.arrive_local
  answer_steps
  all_goals first | rfl | exact fun _ ran => deliver4_paths ran

private theorem local6_paths {p out} (ran : v6.arrive_local mem h now p = ok out) :
    out.1 ≠ .Done → paths6 out.2 = paths6 h := by
  walk ran out
  unfold v6.arrive_local
  answer_steps
  all_goals first | exact fun _ => rfl | exact fun _ ran => deliver6_paths ran

/-- A packet handed up inside the host leaves its IPv6 path estimates alone. -/
theorem arrive_local_paths {packet : Slice U8} {answer}
    (run : Host.arrive_local mem h now packet = ok (answer, h')) (up : answer ≠ .Done) : paths6 h' = paths6 h := by
  suffices ∀ out, Host.arrive_local mem h now packet = ok out → out.1 ≠ .Done → paths6 out.2 = paths6 h from
    this _ run up
  unfold Host.arrive_local
  answer_steps
  all_goals first
    | exact fun _ => rfl
    | exact fun _ ran is => (local4_paths ran).trans (set_paths (by assumption))
    | exact fun _ ran is => (local6_paths ran is).trans (set_paths (by assumption))

/-- The call reads the version, and has the time of the call when it has routes of that version. -/
theorem arrive_local_reads (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) {p : Slice U8} (some_ : 0 < p.length) :
    Host.arrive_local mem host now p =
      if byteAt (wire p.val) 0 / 16 = 4 then (do
        let host ← if host.routes4_len != 0#usize then Host.set_now mem host (callNow now) else ok host
        v4.arrive_local mem host (callNow now) p)
      else if byteAt (wire p.val) 0 / 16 = 6 then (do
        let host ← if host.routes6_len != 0#usize then Host.set_now mem host (callNow now) else ok host
        v6.arrive_local mem host (callNow now) p)
      else ok (.Done, host) := by
  obtain ⟨first, read, value⟩ := ok_of_spec (Slice.index_usize_spec p 0#usize some_)
  obtain ⟨version, shift, is⟩ := ok_of_spec (show first >>> 4#i32 ⦃ v => v.val = first.val >>> 4 ⦄ by
    step as ⟨v, same⟩; exact same)
  have value : version.val = byteAt (wire p.val) 0 / 16 := by
    rw [is, Nat.shiftRight_eq_div_pow, value, byteAt_wire _ _ some_]; rfl
  have four : version = 4#u8 ↔ byteAt (wire p.val) 0 / 16 = 4 := by
    rw [← value]; exact ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq (show _ = (4#u8).val from e)⟩
  have six : version = 6#u8 ↔ byteAt (wire p.val) 0 / 16 = 6 := by
    rw [← value]; exact ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq (show _ = (6#u8).val from e)⟩
  have full : core.slice.Slice.is_empty p = ok false := by
    simp [core.slice.Slice.is_empty, Nat.pos_iff_ne_zero.mp some_]
  unfold Host.arrive_local
  simp only [call_time_eq, full, read, shift, bind_ok, four, six, Bool.false_eq_true, ↓reduceIte]

/-- An IPv4 packet leaves the IPv6 path estimates alone, whatever becomes of it. -/
theorem arrive_local_paths4 {packet : Slice U8} {answer} (run : Host.arrive_local mem h now packet = ok (answer, h'))
    (four : byteAt (wire packet.val) 0 / 16 = 4) : paths6 h' = paths6 h := by
  have some_ : 0 < packet.length := Nat.pos_of_ne_zero fun none_ => by
    rw [List.length_eq_zero_iff.mp none_] at four; cases four
  rw [arrive_local_reads _ _ some_, ite_eq_left four] at run
  obtain ⟨_, clock, run⟩ := Library.bind_ok_inv run
  exact (local4_paths run).trans (set_paths clock)

end IpLayerTop
