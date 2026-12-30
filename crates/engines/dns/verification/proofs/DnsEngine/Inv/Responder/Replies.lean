import DnsEngine.Inv.Responder.Allowed

/-! # When a reply serves a query, whichever way the two travel

`Dns.Run.ServedOk` judges a query and its reply with the endpoints between which they went. `Replies` is the part that does not depend on them. A
call that sends the reply between endpoints that the transport allows then meets the whole of it (`Replies.served`). -/

namespace DnsResponderRun

/-- The server `p` may answer the octets `query`, which came on the transport `on`, with `octets`. -/
structure Replies (p : Dns.Run.Responder) (on : Dns.Transport) (query octets : Dns.Bytes) : Prop where
  undecoded : ∀ err, Dns.decodeWith p.opq query = .error err → ∃ reply, Dns.Encodes reply octets ∧ Dns.Run.UndecodedReply p query reply ∧
    Dns.ResponseRRSetRules reply ∧ reply.header.ad = false ∧ octets.length ≤ 512
  decoded : ∀ q, Dns.decodeWith p.opq query = .ok q → ∃ full reply, Allowed p on q full reply octets ∧ reply.header.ad = false

theorem Replies.served {p : Dns.Run.Responder} {on : Dns.Transport} {query octets : Dns.Bytes} (is : Replies p on query octets)
    {src dst rs rd : Dns.Endpoint} (udp : on = .udp → Dns.UdpReplyAddressing p.permitted p.addresses src dst rs rd)
    (tcp : ∀ connection, on = .tcp connection → rs = dst ∧ rd = src) :
    Dns.Run.ServedOk p { on, src, dst, query, reply := some (rs, rd, octets), sessionUnavailable := false } := by
  refine ⟨fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_⟩
  rintro _ _ _ ⟨⟩
  refine ⟨⟨rfl, fun _ _ => rfl⟩, udp, tcp, fun err read => ?_, fun q read => ?_⟩
  · obtain ⟨reply, encodes, answer, rules, ad, few⟩ := is.undecoded err read
    refine ⟨reply, encodes, answer, rules, fun _ set => (nomatch ad.symm.trans set), ?_, fun _ => few.trans (le_max_left _ _)⟩
    cases on with
    | udp => dsimp only; split <;> first | exact few.trans (le_max_left _ _) | exact few
    | tcp => exact few.trans (by decide)
  · obtain ⟨full, reply, allowed, ad⟩ := is.decoded q read
    obtain ⟨whole, cut⟩ := allowed.cut
    exact ⟨full, whole, reply, cut, fun _ set => (nomatch ad.symm.trans set), allowed.rules⟩

end DnsResponderRun
