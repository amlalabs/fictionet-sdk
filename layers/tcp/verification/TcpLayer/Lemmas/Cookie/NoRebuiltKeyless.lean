import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.Tag

/-! # No rebuilt entry, read at a relation's key

`own_rebuilt_false` reads `HostReads` with no cookie tag. A relation carries the
tag of its key (`tcpCookieTags cookieKey`); with no key installed
(`NoCookieKey cookieKey`) that tag is `none` and the flag is `false` as before.
-/

open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookie

/-- `own_rebuilt_false` at a relation's key, with no key installed. -/
theorem own_rebuilt_false_keyless {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32} [noCookie : NoCookieKey cookieKey]
    {Message : Type}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {log : List (HostEv Message)}
    {cs : Nat → List (Inc Message)}
    (reads : HostReads cfgOf secret tolPpm cfg log cs (tcpCookieTags cookieKey)) {nm : Nat}
    (named : nm ∈ names log) {c : Inc Message} (mem : c ∈ cs nm) :
    c.own.any Ev.isRebuilt = false := by
  obtain ⟨rfl⟩ := noCookie
  exact own_rebuilt_false reads named mem

end TcpLayerCookie
