import RfcFormIpHost

/-! # An Echo Request in fragments is let go while the ring is full -/

set_option autoImplicit false

namespace FictionetSpec.Ip.Host.Whole

/-- With every place of the ring taken, an Echo Request whose fragments are all there may go without its answer. -/
theorem step_dropReasm4_unanswered {cfg : HostConfig} {ch : Choices} {q q' : State} {k : Key} {r : Reassembly} {n code : Nat}
    {z : Zero} {body : List UInt8} (mem : (k, r) ∈ q.reasm) (key : ∃ s d p i, k = .v4 s d p i) (finished : Finished r n z)
    (full : q.ring ≤ q.messages) (fits : FitsReassembly4 cfg q.reassembly_data4 z.header.length n)
    (reassembles : Reassembles r.fragments n body) (ecn : ReassemblyEcn r.fragments code)
    (echo : v4Protocol (reassembledEcn4 z.header n code ++ body) = 1 ∧
      byteAt (payload4 (reassembledEcn4 z.header n code ++ body)) 0 = 8)
    (gone : q' = { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)), held := if q.held = some k then none else q.held }) :
    Step cfg ch q (.dropReasm4 k) q' :=
  ⟨r, mem, key, .inl ⟨n, z, finished, .inr ⟨full, fits, body, code, reassembles, ecn, echo⟩⟩, gone⟩

end FictionetSpec.Ip.Host.Whole
