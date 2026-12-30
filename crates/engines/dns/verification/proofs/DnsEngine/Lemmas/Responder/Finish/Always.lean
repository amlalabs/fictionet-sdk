import DnsEngine.Lemmas.Responder.Finish.Question

/-! # `finish` on a reply that is always truncated

`finish` then gives the message the octets of the header, the question and an OPT record without options, and no more. So the records are left
out, and an extended error too. TC is set when something that is required is missing (`mustAskAgain`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderError DnsEffect.Responder.Write

set_option autoImplicit false

namespace DnsResponderFinish

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X} {Q : responder.read.Query}
  {rp : responder.write.Reply} {qs : List Dns.Question} {an ns glue extra : List Dns.RR}

/-- The reply `rp` has a record that its client needs, or an extended error. -/
def mustAskAgain (rp : responder.write.Reply) (an ns : List Dns.RR) : Bool := !an.isEmpty || !ns.isEmpty || (rp.opt && rp.blocked)

/-- The reply `rp` without records and extended error, with TC as `tc`. -/
def bareOf (payload : Std.U16) (Q : responder.read.Query) (rp : responder.write.Reply) (qs : List Dns.Question) (tc : Bool) : Dns.Message :=
  DnsResponderTrunc.reply (replyHeader Q rp tc) qs [] [] (optFor payload Q { rp with blocked := false }) []

/-- Records take octets. -/
theorem no_records {H H' : Dns.Header} {oo : Option Dns.Opt} {ar : List Dns.RR}
    (fits : (Dns.Encode.message (DnsResponderTrunc.reply H qs an ns oo ar)).length ≤
      (Dns.Encode.message (DnsResponderTrunc.reply H' qs [] [] oo [])).length) : an = [] ∧ ns = [] ∧ ar = [] := by
  have none_ {l : List Dns.RR} (is : (l.flatMap Dns.Encode.rr).length = 0) : l = [] := by
    cases l with
    | nil => rfl
    | cons x l => simp [Dns.Encode.rr] at is
  rw [message_length, message_length] at fits
  simp only [List.flatMap_nil, List.length_nil] at fits
  exact ⟨none_ (by omega), none_ (by omega), none_ (by omega)⟩

/-- The header, the question and an OPT record without options. -/
theorem Sendable.bare_length (is : Sendable MI s Q rp qs an ns glue extra) (tc : Bool) :
    (Dns.Encode.message (bareOf s.config.udp_payload Q rp qs tc)).length = headSize rp + if rp.opt then 11 else 0 := by
  obtain ⟨_, _, ready⟩ := is.staged rp.blocked
  obtain ⟨_, _, at_⟩ := ready.staged
  have asked := at_.question_len
  rw [bareOf, message_length, asked, headSize]
  cases rp.echo <;> cases opt : rp.opt <;>
    simp [optFor, addsOf, optOf, Dns.Encode.additional, Dns.Encode.opt] <;> omega

/-- The octets that `finish` gives the message: those of the bare reply, or none when an extended error is left out, which the reply must tell. -/
theorem Sendable.always_room (is : Sendable MI s Q rp qs an ns glue extra) (on : responder.Transport) :
    ∃ room blocked, responder.write.Server.room MI s Q rp on .Always = ok (room, { rp with blocked }) ∧ (rp.opt && blocked) = false ∧
      room.val = if rp.opt && rp.blocked then 0 else (Dns.Encode.message (bareOf s.config.udp_payload Q rp qs true)).length := by
  have few : (Dns.Encode.message (bareOf s.config.udp_payload Q rp qs true)).length ≤ 282 :=
    truncated_few (Q := Q) (rp := { rp with blocked := false }) s.config.udp_payload is.one is.valid
  obtain ⟨room, isRoom⟩ : ∃ room : Usize, room.val = (Dns.Encode.message (bareOf s.config.udp_payload Q rp qs true)).length :=
    ⟨UScalar.ofNatCore _ (by scalar_tac), UScalar.ofNatCore_val_eq _⟩
  have size := isRoom.trans (is.bare_length true)
  simp only [room_effect]
  rcases Bool.eq_false_or_eq_true rp.opt with opt | opt
  · rcases Bool.eq_false_or_eq_true rp.blocked with blocked | blocked
    · exact ⟨0#usize, false, .error opt blocked, by simp, by simp [opt, blocked]⟩
    · exact ⟨room, rp.blocked, .noError opt blocked (by simpa [opt] using size), by simp [blocked], by simpa [blocked] using isRoom⟩
  · exact ⟨room, rp.blocked, .noOpt opt (by simpa [opt] using size), by simp [opt], by simpa [opt] using isRoom⟩

theorem Sendable.always (hlaw : DnsResponderArena.MemoryLawful MI) (is : Sendable MI s Q rp qs an ns glue extra) (on : responder.Transport)
    {out : Slice U8} (short : out.length + 65600 ≤ Usize.max) : ∃ outcome s' out', responder.write.Server.finish MI s Q rp on .Always out = ok (outcome, s', out') ∧
      WholeOrNoRoom (bareOf s.config.udp_payload Q rp qs (mustAskAgain rp an ns)) out out' outcome := by
  obtain ⟨room, blocked, isRoom, unblocked, size⟩ := is.always_room on
  have sameOpt : optFor s.config.udp_payload Q { rp with blocked } = optFor s.config.udp_payload Q { rp with blocked := false } := by
    cases opt : rp.opt <;> simp_all [optFor]
  have sameLength := DnsResponderTrunc.message_length_header (replyHeader Q rp true) (replyHeader Q rp false) qs [] []
    (optFor s.config.udp_payload Q { rp with blocked := false }) []
  have some_ {H qs an ns oo ar} : 0 < (Dns.Encode.message (DnsResponderTrunc.reply H qs an ns oo ar)).length := by rw [message_length]; omega
  -- What fits in the room has no records.
  have fitting {ar : List Dns.RR} (fits : (Dns.Encode.message (messageOf s.config.udp_payload Q { rp with blocked } qs an ns ar)).length ≤ room.val) :
      messageOf s.config.udp_payload Q { rp with blocked } qs an ns ar = bareOf s.config.udp_payload Q rp qs (mustAskAgain rp an ns) := by
    rw [messageOf, sameOpt] at fits ⊢
    cases told : rp.opt && rp.blocked with
    | true => rw [size, told, ite_eq_left rfl] at fits; exact absurd fits (not_le.mpr some_)
    | false =>
      rw [size, told, ite_eq_right (by simp)] at fits
      obtain ⟨rfl, rfl, rfl⟩ := no_records fits
      simp only [mustAskAgain, told]
      rfl
  have isBare sent (chosen : Chosen room.val (messageOf s.config.udp_payload Q { rp with blocked } qs an ns (glue ++ extra))
      (messageOf s.config.udp_payload Q { rp with blocked } qs an ns glue) (truncatedOf s.config.udp_payload Q { rp with blocked } qs) sent) :
      sent = bareOf s.config.udp_payload Q rp qs (mustAskAgain rp an ns) := by
    cases chosen with
    | whole fits | required _ fits => exact fitting fits
    | truncated _ over =>
      have must : mustAskAgain rp an ns = true := by
        by_contra not
        simp only [mustAskAgain, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, not_or, not_not, Bool.not_eq_true] at not
        obtain ⟨⟨rfl, rfl⟩, told⟩ := not
        obtain rfl := is.referral rfl
        rw [size, told, ite_eq_right (by simp), messageOf, sameOpt] at over
        exact absurd sameLength (ne_of_gt over)
      rw [must, truncatedOf, sameOpt]
      rfl
  obtain ⟨sent, chosen, sends⟩ := is.finish hlaw isRoom (by
    have few := truncated_short (Q := Q) (rp := { rp with blocked := false }) s.config.udp_payload is.one is.valid
    rw [size]
    split
    · omega
    · exact few.trans (by decide)) (fun sent chosen => by
    obtain ⟨fits, rules, -⟩ := question_allowed (Q := Q) (rp := { rp with blocked := false }) s.config.udp_payload is.one is.valid is.rcode rfl
      (mustAskAgain rp an ns)
    exact isBare sent chosen ▸ ⟨fits, rules⟩)
  exact isBare sent chosen ▸ sends short

end DnsResponderFinish
