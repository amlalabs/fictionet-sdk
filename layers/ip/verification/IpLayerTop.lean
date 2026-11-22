/-! # IP's top theorem in the call form (not built)

The statement the IP layer's proof is to reach, kept here commented out (it
is not a `lean_lib` of this package and nothing imports it). It is the
form's `Calls.MeetsRfc` (`core/verification/LayerRfc.lean`, form3) of the
translated `Takes` instance against the whole-host reading of `rfc/ip`
(`core/verification/rfc-form/RfcFormIpHost.lean`, `Host.Whole.whole`). IP
has no API of its own (`Api.none`).

Still to write before it can be stated:
* `readIp : Reading ...`: the layer's items read as the RFC's, from the
  pieces already written on the helper branches (`ReadUp4`, `ReadUp6`; an
  above item `.unit rq octets` as `FromTransport.send` with the octets as the
  payload; a refusal as `FromTransport.handBack` of the record's packet; a
  frame down as `StackBoundary.Frame` of its next hop, octets and TOS).
* `IpRel`: the reading's `State` read off the layer (`State.owed` from the
  ICMP queue by `IpIcmp4Queue.Owes`, `paths` with no route-cache entry, the
  log ghost), with what crossed.
* `back`, `backUp`: a refusal holds the record it refuses.

Known gaps the proof cannot close by itself, so a hypothesis or a failed
clause names each:
* the form's `header` has no permanent refusal and no unit length (form3
  notice item 4, the lead's): a send with no route, an unassignable source or
  a unit past EMTU_S has no answer the form accepts;
* a reassembled datagram goes up through the held path: the reading has no
  reassembly events (rfc/ip states reassembly as contracts, no host
  transition);
* the RFC 1122 3.2.2.6 Echo MUST with a full ICMP queue (two slots): covered
  only by form3's room rule (`Owes`), weakened: yes.

```
-- theorem ip_meets_rfc {B : Type} (iR iM) (cfg : Config) (ok : ConfigOk cfg) :
--     Machines.Calls.MeetsRfc (ipTakes iR iM) (Machines.Calls.Api.none (Ip B))
--       (FictionetSpec.Ip.Host.Whole.whole (hostOf cfg) ipChoices) readIp
--       1500 back backUp (IpRel cfg) := by
--   sorry
```
-/
