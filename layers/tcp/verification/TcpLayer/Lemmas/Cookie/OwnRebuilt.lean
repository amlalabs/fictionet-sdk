import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.OpensFrame

/-! # A record's rebuilt events, at any cookie tag

With a cookie tag a record's own events may hold rebuilt entries: the
<SYN> and <SYN,ACK> of a connection opened from a cookie (RFC 4987 3.6).
`CookieOpensOk` allows nothing else, so a rebuilt event of a record is a
received or a sent segment. With no tag there is none (`own_rebuilt_false`).
-/

open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false

namespace TcpLayerCookie

variable {Message : Type}

/-- A record's rebuilt event is a received or a sent segment, at any tag. -/
theorem own_rebuilt_shape {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {log : List (HostEv Message)}
    {cs : Nat → List (Inc Message)} {cookies : Option Cookie.Tag}
    (reads : HostReads cfgOf secret tolPpm cfg log cs cookies) {nm : Nat} (named : nm ∈ names log)
    {c : Inc Message} (mem : c ∈ cs nm) {e : Entry Message} (inOwn : Ev.rebuilt e ∈ c.own) :
    (∃ r m, e = .received r m) ∨ ∃ s sm, e = .sent s sm := by
  have flat : Ev.rebuilt e ∈ ((cs nm).map fun d => d.own).flatten :=
    List.mem_flatten.mpr ⟨c.own, List.mem_map.mpr ⟨c, mem, rfl⟩, inOwn⟩
  rw [← (reads.1 nm named).ownEvents] at flat
  obtain ⟨x, inSub, hx⟩ := List.mem_map.mp flat
  obtain ⟨i, at_i⟩ := List.mem_iff_getElem?.mp (conn_mem_of_mem_subLog inSub)
  exact rebuilt_received_or_sent reads.2.cookieOpensOk at_i hx

end TcpLayerCookie
