import Dns.Witnesses.Fixtures

section

namespace Dns.Satisfiable
open Dns.Encode Dns.Run Dns.Resolver
set_option linter.unusedSimpArgs false
attribute [local simp] Message.records Message.additionalRRs Message.opt? Message.rcode isTsigOrSig0 Rcode.baseLimit RRType.isQueryOnly RRClass.any Rcode.formErr Rcode.badVers Rcode.noError Rcode.nxDomain Rcode.notImp StandardQuestionOverflow RRType.axfr Opt.dnssecOk RRType.a RRType.ns RRType.cname RRType.soa RRType.mx RRType.aaaa RRType.md RRType.mf RRType.mb RRType.mg RRType.mr RRType.any RRType.mailb RRType.maila Opcode.query
theorem decT_r1 : decodeWith true (b r1) = .ok r1 := of_okIs (by decide +kernel)
theorem decT_r2 : decodeWith true (b r2) = .ok r2 := of_okIs (by decide +kernel)
theorem decT_r3 : decodeWith true (b r3) = .ok r3 := of_okIs (by decide +kernel)
theorem dec_q4 : decode (b q4) = .ok q4 := of_okIs (by decide +kernel)
theorem lit_q4 : q4.literalSpelling (b q4) = true := by decide +kernel
theorem decT_r4 : decodeWith true (b r4) = .ok r4 := of_okIs (by decide +kernel)
theorem decT_full5 : decodeWith true (b full5) = .ok full5 := of_okIs (by decide +kernel)
theorem decT_r5 : decodeWith true (b r5) = .ok r5 := of_okIs (by decide +kernel)
theorem decT_r6 : decodeWith true (b r6) = .ok r6 := of_okIs (by decide +kernel)
theorem decT_r7 : decodeWith true (b r7) = .ok r7 := of_okIs (by decide +kernel)
theorem dec_q8 : decode (b q8) = .ok q8 := of_okIs (by decide +kernel)
theorem lit_q8 : q8.literalSpelling (b q8) = true := by decide +kernel
theorem decT_r8 : decodeWith true (b r8) = .ok r8 := of_okIs (by decide +kernel)
theorem decT_q9 : decodeWith true (b q9) = .ok q9 := of_okIs (by decide +kernel)
theorem decT_q10 : decodeWith true (b q10) = .ok q10 := of_okIs (by decide +kernel)
theorem decT_r10 : decodeWith true (b r10) = .ok r10 := of_okIs (by decide +kernel)
theorem decT_q11 : decodeWith true (b q11) = .ok q11 := of_okIs (by decide +kernel)
theorem decT_r11 : decodeWith true (b r11) = .ok r11 := of_okIs (by decide +kernel)
theorem enc_q10 : Encodes q10 (b q10) := ⟨⟨q10, dec_q10, rfl⟩, lit_q10, sr_q10⟩
theorem enc_q11 : Encodes q11 (b q11) := ⟨⟨q11, dec_q11, rfl⟩, lit_q11, sr_q11⟩
theorem tr_q10 : Truncation 512 q10 r10 (some (b r10)) r10 (b r10) :=
  truncation_whole rt_q10_r10 (by decide) enc_r10 (by decide +kernel)
theorem tr_q11 : Truncation 512 q11 r11 (some (b r11)) r11 (b r11) :=
  truncation_whole rt_q11_r11 (by decide) enc_r11 (by decide +kernel)

#print axioms satisfiable

end Dns.Satisfiable

end

section

namespace Dns.Liveness
open Dns.Run Dns.Resolver
/-- The premise can hold: the world's two pipelined queries, delivered one
octet at a time. -/
example : (Satisfiable.stream.map fun x => [x]).foldl receive ([], []) =
    ([], [Satisfiable.b Satisfiable.q6, Satisfiable.b Satisfiable.q7]) := by
  apply every_frame_delivered
  · decide +kernel
  · have : ∀ l : Bytes, (l.map fun x => [x]).flatten = l := fun l => by
      induction l <;> simp_all
    rw [this]
    simp [Satisfiable.stream]

/-- The premise can hold: the world's two pipelined queries, answered in the
other order. -/
example : TcpRun [Satisfiable.q6, Satisfiable.q7] [Satisfiable.r7, Satisfiable.r6] [] :=
  .step Satisfiable.tcpStep.1 (.step Satisfiable.tcpStep.2 (.done []))

end Dns.Liveness

end

section

namespace Dns.ResponderWitnesses
open Dns.Run Dns.Satisfiable Dns.Roles Dns.Encode
/-- RFC 8906 1 and RFC 1034 4.3.5: dropping an AXFR query that came over UDP
fails `ServedOk`; it is answered, with an error. -/
theorem silent_axfr_udp :
    ¬ ServedOk Satisfiable.responder ⟨.udp, client 40020, server, b qAxfr, none, false⟩ := by
  intro h
  have hdir : DirectedToResponder Satisfiable.responder
      ⟨.udp, client 40020, server, b qAxfr, none, false⟩ :=
    ⟨(fun _ hc => by cases hc), fun _ => ⟨List.mem_singleton_self _, by decide⟩⟩
  have := h.1 hdir (Or.inr ⟨by decide +kernel, by decide +kernel⟩)
  cases this

section BesideCname
open Dns.AuditWitnesses
end BesideCname
end Dns.ResponderWitnesses

end
