import DnsAuditWitnesses

/-!
# Witnesses for the responder rules on replies, sizes, zone transfers and idle connections

Each rule below has a positive witness (a concrete run or message the rule
allows, exercising the rule's own branch) and a negative witness (a concrete
run or message aimed at the rule's requirement, which the rule refuses):

* every query gets a reply (`ServedOk`, RFC 8906 1);
* a UDP reply fits the responder's own maximum payload (`responderLimit`,
  RFC 6891 6.2.3 and 6.2.4, RFC 1035 4.1.1);
* octets that do not decode with an OPCODE the responder does not implement
  get NOTIMP (`UndecodedReply`, `NotImpOctetsReply`, RFC 8906 3.1.4);
* an AXFR is answered with an error or the zone's SOA first
  (`AxfrAnswerOk`, RFC 1034 4.3.5);
* a TCP connection idle for the server's idle period is closed
  (`ServerIdleTimeoutRecommended`, RFC 7766 6.2.3 and 6.2.4, RFC 1035 4.2.2).
-/

namespace Dns.ResponderWitnesses

open Dns.Run Dns.Satisfiable Dns.Roles Dns.Encode

set_option maxRecDepth 100000

/-! ## A reply to every query -/

/-- The world's server answers the `www.ex. A` query: `ServedOk` holds with
its reply. -/
theorem replied_standard : ServedOk Satisfiable.responder s1 := served_s1

/-- RFC 8906 1: withholding the reply to an ordinary standard query (`www.ex.
A`, one question, EDNS version 0, nothing the other rules single out) fails
`ServedOk`. -/
theorem silent_standard : ¬ ServedOk Satisfiable.responder { s1 with reply := none } := by
  intro h
  have := h.1 (fun _ hc => by cases hc) (Or.inr ⟨by decide +kernel, by decide +kernel⟩)
  cases this

/-- An AXFR query for the world's zone. -/
@[simp] def qAxfr : Message := ⟨hdr 20 false 0 false false 0, [⟨exN, 252, 1⟩], [], [], []⟩

/-- RFC 8906 1 and RFC 1034 4.3.5: dropping an AXFR query that came over UDP
fails `ServedOk`; it is answered, with an error. -/
theorem silent_axfr_udp :
    ¬ ServedOk Satisfiable.responder ⟨.udp, client 40020, server, b qAxfr, none, false⟩ := by
  intro h
  have := h.1 (fun _ hc => by cases hc) (Or.inr ⟨by decide +kernel, by decide +kernel⟩)
  cases this

/-! ## The responder's own maximum UDP payload -/

/-- The world's server with a largest UDP payload of 1232 octets. -/
def capped : Responder := { Satisfiable.responder with udpPayload := 1232 }

/-- The forwarder's query offers 4096 octets; the capped server's channel
for it is 1232 octets. -/
theorem capped_limit : responderLimit capped .udp qf' = 1232 := by decide

theorem tr_qf'_1232 : Truncation 1232 qf' rf' (some (b rf')) rf' (b rf') :=
  truncation_whole rt_qf'_rf' (by decide) enc_rf' (by decide +kernel)

/-- The capped server answers the forwarder's query with a reply within 1232
octets: `ServedOk` holds. -/
theorem capped_served : ServedOk capped f2 := by
  have hd : decodeWith capped.opq f2.query = .ok qf' := decT_qf'
  refine ⟨fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_⟩
  intro rs rd rb h
  obtain ⟨ht, ha, htcp, -, -⟩ := served_f2.2.2.2 rs rd rb h
  simp only [f2, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨ht, ha, htcp, fun err he => ?_, fun q hq => ?_⟩
  · rw [hd] at he
    cases he
  · rw [hd] at hq
    cases hq
    rw [show responderLimit capped f2.on qf' = 1232 from capped_limit]
    exact ⟨rf', some (b rf'), rf', tr_qf'_1232, adResponseRule_of_ad_false _ rfl,
      responderFull_of rfl (by unfold RecursionResponseRules; decide)
        (aaOnly_of (by decide) (by decide)) (by unfold AnswerRRSetsComplete; decide)
        (axfrAnswerOk_of_not (by decide))
        (additional_of (by decide)) (fun h => by simp [Satisfiable.responder] at h)
        (zoneAnswer_of_no_cname rfl (by decide) (by decide) (by decide) (by decide))
        (wildcard_of rfl (by decide) (by decide) (by decide) (by decide))
        (negSoa_of_not (by decide)
          (fun c => Or.inl (terminal_of rfl (List.mem_cons_self ..) rfl rfl rfl (by decide) c)))⟩

/-- RFC 6891 6.2.3 and 6.2.4, RFC 1035 4.1.1: a 1300-octet UDP reply from the
capped server fails `ServedOk`, though the query offered 4096 octets. -/
theorem capped_oversized :
    ¬ ServedOk capped { f2 with reply := some (server, fwdOut, List.replicate 1300 0) } := by
  intro h
  have hd : decodeWith capped.opq
      ({ f2 with reply := some (server, fwdOut, List.replicate 1300 0) } : Served).query =
        .ok qf' := decT_qf'
  obtain ⟨-, -, -, -, hdec⟩ := h.2.2.2 server fwdOut (List.replicate 1300 0) rfl
  obtain ⟨full, fb, r, htr, -, -⟩ := hdec qf' hd
  rw [show ({ f2 with reply := some (server, fwdOut, List.replicate 1300 0) } : Served).on = .udp
    from rfl, capped_limit] at htr
  obtain ⟨-, -, -, -, -, hfits, -⟩ := htr
  exact absurd hfits (by decide)

/-! ## NOTIMP for an OPCODE the responder does not implement -/

/-- A header with OPCODE 15 and QDCOUNT 1, then three octets that are no
question: they do not decode. -/
def opcode15 : Bytes := [0xab, 0xcd, 0x78, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0xff, 0xff, 0xff]

/-- NOTIMP with the header fields copied, no question and no OPT. -/
@[simp] def rNotImp : Message := ⟨hdr 0xabcd true 15 false false 4, [], [], [], []⟩

/-- A FORMERR with the same header fields. -/
@[simp] def rFormErr15 : Message := ⟨hdr 0xabcd true 15 false false 1, [], [], [], []⟩

theorem undecoded_opcode15 : ∃ err, decodeWith true opcode15 = .error err := by
  have hb : (decodeWith true opcode15).toBool = false := by decide +kernel
  cases h : decodeWith true opcode15 with
  | error e => exact ⟨e, rfl⟩
  | ok m =>
    rw [h] at hb
    cases hb

theorem sr_rNotImp : SenderRules rNotImp := by sender_rules

/-- RFC 8906 3.1.4: NOTIMP is the reply the world's server (which implements
only QUERY) owes octets with OPCODE 15 that do not decode. -/
theorem notImp_opcode15 : UndecodedReply Satisfiable.responder opcode15 rNotImp := by
  refine ⟨fun h => absurd h (by decide +kernel), fun _ => ?_⟩
  refine ⟨by decide, by decide, undecoded_opcode15, rfl, by decide, by decide, by decide,
    by decide, ?_, ?_, ?_, ?_, sr_rNotImp⟩
  · intro qs _
    exact Or.inr (Or.inr ⟨by decide, rfl⟩)
  · intro hc
    exact absurd hc (by decide +kernel)
  · intro qo hqo
    have hn : recoveredOpt Satisfiable.responder.opq opcode15 = none := by decide +kernel
    rw [hn] at hqo
    cases hqo
  · intro _ _
    rfl

/-- RFC 8906 3.1.4: FORMERR to those octets fails `UndecodedReply`, which asks
for NOTIMP. -/
theorem formErr_opcode15 : ¬ UndecodedReply Satisfiable.responder opcode15 rFormErr15 := by
  intro h
  have hn := h.2 (by decide +kernel)
  have hrc := hn.2.2.2.2.2.2.2.1
  exact absurd hrc (by decide)

/-! ## AXFR: an error, or the zone's SOA first -/

/-- REFUSED to the AXFR query. -/
@[simp] def rAxfrRefused : Message := ⟨hdr 20 true 0 false false 5, [⟨exN, 252, 1⟩], [], [], []⟩

/-- NOERROR with no zone data to the AXFR query. -/
@[simp] def rAxfrEmpty : Message := ⟨hdr 20 true 0 true false 0, [⟨exN, 252, 1⟩], [], [], []⟩

/-- RFC 1034 4.3.5, "The AXFR may cause an error, such as refused": REFUSED
meets `AxfrAnswerOk`. -/
theorem axfr_refused : AxfrAnswerOk qAxfr rAxfrRefused :=
  fun _ => Or.inl (by decide)

/-- RFC 1034 4.3.5: NOERROR with an empty answer is neither an error nor a
transfer that starts with the zone's SOA, and fails `AxfrAnswerOk`. -/
theorem axfr_empty : ¬ AxfrAnswerOk qAxfr rAxfrEmpty := by
  intro h
  rcases h ⟨⟨exN, 252, 1⟩, by simp, rfl⟩ with hrc | ⟨rr, hrr, -⟩
  · exact hrc (by decide)
  · cases hrr

/-! ## The TCP idle period -/

/-- RFC 7766 6.2.3: with a 30-second idle period, a connection whose last
whole message came 30 seconds ago is closed, and one whose last came under 30
seconds ago may stay open. -/
theorem idle_closed :
    ServerIdleTimeoutRecommended 30000 0 30000 false ∧
    ServerIdleTimeoutRecommended 30000 1000 30999 true := by
  refine ⟨fun _ => rfl, fun h => absurd h (by decide)⟩

/-- RFC 7766 6.2.3 and 6.2.4: a connection held open an hour after its last
whole message, with a 30-second idle period, fails
`ServerIdleTimeoutRecommended`. -/
theorem idle_held : ¬ ServerIdleTimeoutRecommended 30000 0 3600000 true := by
  intro h
  exact absurd (h (by decide)) (by decide)

end Dns.ResponderWitnesses
