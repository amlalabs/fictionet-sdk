import FictionetEngineDns
import Dns.Facts.ProtoSpec
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Responder.Write.Asked
import DnsEngine.Effect.Responder.Write.Limit

/-! # The reply limit against `rfc/dns`

* `asked_rfc`: `responder::write::asked`, the size the requestor can take over
  UDP, is `udpResponseLimit` (RFC 1035 4.2.1, RFC 6891 6.2.3).
* `limit_rfc`: `responder::write::limit`, the largest reply the channel
  carries, is `responderLimit` (RFC 1035 4.1.1, 4.2.1 and 4.2.2, RFC 6891
  6.2.3 to 6.2.5) bounded by the server's no-cookie cap.
* `DnsResponderError.limit_range`: the limit is 512 to 65,535 octets on every channel.

Each reads its call through the call's effect lemma. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResponderNames

/-- The size the requestor can take over UDP (`udpResponseLimit`, RFC 1035 4.2.1, RFC 6891 6.2.3): 512 without OPT, and with OPT the offered payload size, at least 512 and at most a datagram's. -/
theorem asked_rfc (q : responder.read.Query) :
    ∃ l, responder.write.asked q = ok l ∧
      l.val = match q.opt with
        | none => 512
        | some o => min (max 512 o.payload.val) Dns.udpMaxPayload := by
  have hudp : Dns.udpMaxPayload = 65527 := by
    unfold Dns.udpMaxPayload; norm_num
  have hmax := DnsEffect.Responder.Write.UDP_MAX_val
  obtain ⟨l, hl, run⟩ := DnsEffect.Lib.ok_of_spec (DnsEffect.Responder.Write.asked_spec q)
  refine ⟨l, hl, ?_⟩
  have h512 : (512#usize : Std.Usize).val = 512 := rfl
  cases run with
  | plain noOpt => rw [noOpt, h512]
  | small opt below => rw [opt, h512]; simp only [hudp]; omega
  | large opt above => rw [opt]; simp only [hudp]; omega
  | offered opt atLeast atMost size => rw [opt]; simp only [hudp]; omega

/-- The channel a reply goes on bounds its size (`responderLimit`, RFC 1035 4.1.1, 4.2.1 and 4.2.2, RFC 6891 6.2.3 to 6.2.5): over TCP a frame's 65,535 octets; over UDP the size the requestor can take (`asked_rfc`), no more than the server's own largest payload `own`, and no more than its no-cookie cap `nocookie`, each at least 512. -/
theorem limit_rfc (on : responder.Transport) (q : responder.read.Query) (own nocookie : Std.U16) :
    ∃ l, responder.write.limit on q own nocookie = ok l ∧
      l.val = match on, q.opt with
        | .Tcp, _ => Dns.tcpMessageLimit
        | .Udp, none => min 512 (min (max 512 own.val) (max 512 nocookie.val))
        | .Udp, some o =>
          min (min (max 512 o.payload.val) Dns.udpMaxPayload)
            (min (max 512 own.val) (max 512 nocookie.val)) := by
  have htcp : Dns.tcpMessageLimit = 65535 := by
    unfold Dns.tcpMessageLimit; norm_num
  cases on with
  | Tcp =>
    refine ⟨responder.write.TCP_LIMIT,
      (DnsEffect.Responder.Write.limit_effect .Tcp q own nocookie _).mpr .tcp, ?_⟩
    show responder.write.TCP_LIMIT.val = Dns.tcpMessageLimit
    rw [DnsEffect.Responder.Write.TCP_LIMIT_val, htcp]
  | Udp =>
    obtain ⟨a, ha, hav⟩ := asked_rfc q
    obtain ⟨n, hn⟩ : ∃ n : Std.Usize,
        n.val = min (max nocookie.val 512) (min (max own.val 512) a.val) := by
      have h512 : (512#usize : Std.Usize).val = 512 := rfl
      have hown : (UScalar.cast .Usize own).val = own.val := by scalar_tac
      have hnc : (UScalar.cast .Usize nocookie).val = nocookie.val := by scalar_tac
      by_cases h1 : max nocookie.val 512 ≤ min (max own.val 512) a.val
      · by_cases hns : nocookie.val < 512
        · exact ⟨512#usize, by omega⟩
        · exact ⟨UScalar.cast .Usize nocookie, by omega⟩
      · by_cases hbig : max own.val 512 < a.val
        · by_cases hsmall : own.val < 512
          · exact ⟨512#usize, by omega⟩
          · exact ⟨UScalar.cast .Usize own, by omega⟩
        · exact ⟨a, by omega⟩
    refine ⟨n, (DnsEffect.Responder.Write.limit_effect .Udp q own nocookie n).mpr (.udp ha hn), ?_⟩
    cases hopt : q.opt <;> simp only [hopt] at hav ⊢ <;> omega

end DnsResponderNames

namespace DnsResponderError

/-- `limit` is 512 to 65,535 octets on every channel. -/
theorem limit_range (on : responder.Transport) (Q : responder.read.Query) (own nocookie : Std.U16) :
    ∃ l, responder.write.limit on Q own nocookie = ok l ∧ 512 ≤ l.val ∧ l.val ≤ 65535 := by
  obtain ⟨l, hl, hv⟩ := DnsResponderNames.limit_rfc on Q own nocookie
  refine ⟨l, hl, ?_⟩
  rw [hv]
  have hudp : Dns.udpMaxPayload = 65527 := by unfold Dns.udpMaxPayload; norm_num
  have htcp : Dns.tcpMessageLimit = 65535 := by unfold Dns.tcpMessageLimit; norm_num
  cases on <;> cases Q.opt <;> simp [hudp, htcp]

end DnsResponderError
