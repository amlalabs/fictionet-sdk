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
  6.2.3 and 6.2.5).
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

/-- The channel a reply goes on bounds its size (`responderLimit`, RFC 1035 4.1.1, 4.2.1 and 4.2.2, RFC 6891 6.2.3 and 6.2.5): over TCP a frame's
65,535 octets; over UDP the size the requestor can take (`asked_rfc`), and no more than the server's longest reply `most`, at least 512. -/
theorem limit_rfc (on : responder.Transport) (q : responder.read.Query) (most : Std.U16) :
    ∃ l, responder.write.limit on q most = ok l ∧
      l.val = match on, q.opt with
        | .Tcp, _ => Dns.tcpMessageLimit
        | .Udp, none => 512
        | .Udp, some o => min (min (max 512 o.payload.val) Dns.udpMaxPayload) (max 512 most.val) := by
  obtain ⟨n, run, limit⟩ := DnsEffect.Lib.ok_of_spec (DnsEffect.Responder.Write.limit_spec on q most)
  refine ⟨n, run, ?_⟩
  cases limit with
  | tcp => rw [DnsEffect.Responder.Write.TCP_LIMIT_val]; norm_num [Dns.tcpMessageLimit]
  | udp ask pick =>
    obtain ⟨a, asked, size⟩ := asked_rfc q
    obtain rfl := DnsEffect.Lib.ok_inj (asked.symm.trans ask)
    cases opt : q.opt <;> simp only [opt] at size ⊢ <;> omega

end DnsResponderNames

namespace DnsResponderError

/-- `limit` is 512 to 65,535 octets on every channel. -/
theorem limit_range (on : responder.Transport) (Q : responder.read.Query) (most : Std.U16) :
    ∃ l, responder.write.limit on Q most = ok l ∧ 512 ≤ l.val ∧ l.val ≤ 65535 := by
  obtain ⟨l, hl, hv⟩ := DnsResponderNames.limit_rfc on Q most
  refine ⟨l, hl, ?_⟩
  rw [hv]
  have hudp : Dns.udpMaxPayload = 65527 := by unfold Dns.udpMaxPayload; norm_num
  have htcp : Dns.tcpMessageLimit = 65535 := by unfold Dns.tcpMessageLimit; norm_num
  cases on <;> cases Q.opt <;> simp [hudp, htcp]

end DnsResponderError
