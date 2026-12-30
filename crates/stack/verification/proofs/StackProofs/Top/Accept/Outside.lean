import StackProofs.Acceptance.Sent

/-! # A dial of which nothing came inside the host

While `Outside` stands, all that came for a dial came in frames: no packet of the other end went inside the host since. -/

open TcpProtoSpec.HostCalls (tcpOcts)

set_option autoImplicit false

namespace StackAccept

variable {s : Settings} {r more : Records} {d : Dial}

/-- No packet of the other end of `d` with a segment that is as `K` says went inside the host since the dial. -/
def Outside (s : Settings) (r : Records) (d : Dial) (K : TcpProtoSpec.Bytes → Prop := fun _ => True) : Prop :=
  ¬ WentInside s r d fun packet => ComesBack packet d.toFlow ∧ K (tcpOcts (segmentIn (isV6 d.remote.address) packet))

theorem Outside.of_none {K : TcpProtoSpec.Bytes → Prop} (none_ : ¬ WentInside s r d (ComesBack · d.toFlow)) : Outside s r d K :=
  fun ⟨e, there, now, ev, taken, f, packet, is, since, down, bytes, back, _⟩ =>
    none_ ⟨e, there, now, ev, taken, f, packet, is, since, down, bytes, back⟩

theorem Outside.mono {K : TcpProtoSpec.Bytes → Prop} {r' : Records} (within : r.ipLog ⊆ r'.ipLog) (outside : Outside s r' d K) :
    Outside s r d K :=
  fun ⟨e, there, is⟩ => outside ⟨e, within there, is⟩

theorem Outside.before {K : TcpProtoSpec.Bytes → Prop} (outside : Outside s (r.and more) d K) : Outside s r d K :=
  outside.mono (List.subset_append_left ..)

end StackAccept
