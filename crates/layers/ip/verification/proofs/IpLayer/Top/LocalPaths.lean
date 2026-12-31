import IpLayer.Lemmas.V6.Arrive.V6Deliver
import IpLayer.Lemmas.V6.Icmp.ReplyQuote
import IpLayer.Lemmas.V4.Deliver.V4Deliver
import IpLayer.Lemmas.FitsPath6
import FictionetLayerIp.Groups.Host_arrive_local

/-! # Turning a packet back inside the host

A Packet Too Big about an Echo Reply stays at IP. Any packet handed
up by the local arrival therefore leaves the IPv6 path table alone. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerFrontFitting IpLayerMoves IpLayerWire IpLayerV6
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

private theorem set_paths {c : Bool} (ran : (if c then Host.set_now mem h now else ok h) = ok h') :
    paths6 h' = paths6 h := by
  split at ran
  · unfold Host.set_now at ran
    obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨⟨_, _⟩, -, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    split at ran <;> cases Library.ok_inj ran <;> rfl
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

private theorem answer_room_paths {room : Bool} (ran : Host.room_for_answer mem h now = ok (room, h')) :
    paths6 h' = paths6 h := by
  rw [IpEffect.room_for_answer_eq] at ran
  obtain ⟨settled, run, done⟩ := Library.bind_ok_inv ran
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

private theorem icmp4_paths {arrived p out} (ran : v4.icmp mem h now arrived p = ok out) :
    out.1 ≠ .Done → paths6 out.2 = paths6 h := by
  walk ran out
  unfold v4.icmp
  answer_steps
  all_goals first
    | exact fun _ => rfl
    | exact fun notDone => absurd rfl notDone
    | exact fun _ => (set_paths (by assumption)).trans (tick_paths6 (by assumption))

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
    (ran : v4.deliver mem h now header arrived p = ok out) :
    out.1 ≠ .Done → paths6 out.2 = paths6 h := by
  walk ran out
  unfold v4.deliver
  answer_steps
  · exact fun _ ran => icmp4_paths ran
  · exact fun _ => rfl

private theorem local4_paths {p out} (ran : v4.arrive_local mem h now p = ok out) :
    out.1 ≠ .Done → paths6 out.2 = paths6 h := by
  walk ran out
  unfold v4.arrive_local
  answer_steps
  all_goals first | exact fun _ => rfl | exact fun _ ran => deliver4_paths ran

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
    | exact fun _ ran is => (local4_paths ran is).trans (set_paths (by assumption))
    | exact fun _ ran is => (local6_paths ran is).trans (set_paths (by assumption))

end IpLayerTop
