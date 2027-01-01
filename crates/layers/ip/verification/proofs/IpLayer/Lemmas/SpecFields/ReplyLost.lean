import IpLayer.Lemmas.SpecFields.StepReasm4
import IpLayer.Lemmas.SpecFields.StepReasm6

/-! # The reply to a reassembled datagram is lost

The rules let the datagram of a lost reply go as a full ring does (`Loses`). -/

set_option autoImplicit false

namespace FictionetSpec.Ip.Host.Whole

variable {cfg : HostConfig} {ch : Choices} {q : State} {k : Key} {r : Reassembly} {n code : Nat} {z : Zero}
  {body : List UInt8} {no : Machines.Storage.Refusal}

/-- The state without the reassembly `k`, with the refusal `no` on record. -/
def State.lostReply (q : State) (k : Key) (no : Machines.Storage.Refusal) : State :=
  { q with
    reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)), held := if q.held = some k then none else q.held,
    refused := q.refused ++ [no] }

/-- The reply to an Echo Request put together from IPv4 fragments. -/
theorem loses_completed4 (mem : (k, r) ∈ q.reasm) (key : ∃ s d p i, k = .v4 s d p i) (finished : Finished r n z)
    (fits : FitsReassembly4 cfg q.reassembly_data4 z.header.length n) (reassembles : Reassembles r.fragments n body)
    (ecn : ReassemblyEcn r.fragments code) (icmp : v4Protocol (reassembledEcn4 z.header n code ++ body) = 1)
    (echo : byteAt (payload4 (reassembledEcn4 z.header n code ++ body)) 0 = 8)
    (asks : q.Asks (z.header.length + n + 48) ∧ q.MayAsk (q.kept + (z.header.length + n + 48)) no) :
    Loses cfg ch q no (.completed k) (q.lostReply k no) :=
  ⟨.inl (StepDropReasm4Facts.step_of (q := q.full) mem key ⟨.finished { length := n, zero := z, finished, reason := .inr ⟨{
      body, code, queue_full := Nat.min_le_right _ _, fits, reassembles, ecn, icmp_protocol := icmp, echo }⟩ }⟩ rfl),
    rfl, ⟨r, n, z, mem, finished, asks⟩, rfl⟩

/-- The reply to an ICMPv6 message put together from IPv6 fragments, or the error for its headers. -/
theorem loses_completed6 (mem : (k, r) ∈ q.reasm) (key : ∃ s d i, k = .v6 s d i) (finished : Finished r n z)
    (reassembles : Reassembles r.fragments n body) (ecn : ReassemblyEcn r.fragments code)
    (needs : (∃ position, Accepted6 cfg (rebuildEcn6 z body code) 58 position) ∨
      ∃ e, Ipv6HasError (protocolConfig6 cfg) (rebuildEcn6 z body code) e)
    (asks : q.Asks (z.header.length + n + 48) ∧ q.MayAsk (q.kept + (z.header.length + n + 48)) no) :
    Loses cfg ch q no (.completed k) (q.lostReply k no) :=
  ⟨.inr (StepDropReasm6Facts.step_of (q := q.full) mem key ⟨.finished { length := n, zero := z, finished, reason := .inr ⟨{
      body, code, queue_full := Nat.min_le_right _ _, reassembles, ecn, needs_reply := needs }⟩ }⟩ rfl),
    rfl, ⟨r, n, z, mem, finished, asks⟩, rfl⟩

end FictionetSpec.Ip.Host.Whole
