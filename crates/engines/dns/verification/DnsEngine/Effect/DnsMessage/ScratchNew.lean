import FictionetEngineDns

/-! # `Scratch::new`, the one place proofs read it

`Scratch::new` makes the encoder's scratch area: a chain table with every
entry 0 and nothing stopped (`Chains::empty`). `scratch_new_eq` states it as
`scratchNew`. It is the only proof that unfolds
`dns_message.Scratch.new` or `dns_message.Chains.empty`. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace DnsEffect.DnsMessage

/-- The scratch area `Scratch::new` makes. -/
def scratchNew : fictionet_proto_dns.dns_message.Scratch :=
  { chains := { last := Array.repeat 16384#usize 0#u16, stop := 0#usize } }

/-- The effect of `Scratch::new`. -/
theorem scratch_new_eq : fictionet_proto_dns.dns_message.Scratch.new = ok scratchNew := by
  unfold fictionet_proto_dns.dns_message.Scratch.new fictionet_proto_dns.dns_message.Chains.empty
  simp only [bind_ok]
  rfl

end DnsEffect.DnsMessage
