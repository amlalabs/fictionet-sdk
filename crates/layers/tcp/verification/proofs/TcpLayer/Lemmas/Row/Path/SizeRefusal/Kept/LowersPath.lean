import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.PathLimit

/-! # Whether a size refusal lowers the path limit, under every reading

`lowersPath_last`: under the reading the row matches, a size refusal `limit`
lowers the path limit of the record's current log exactly when it is at
least the TCP header and `MIN_DEVICE_MSS` and below the log's path limit;
every other reading agrees (`lowersPath_hostReads_eq_any`).
`cfgPath_indep`: the path limit of the TCP layer's configuration does not
depend on its receive buffer or key. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowPath

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerSizeRefusal

variable {cookies : Option TcpProtoSpec.Cookie.Tag}

/-- `pathLimit` reads only the opening path limit of the configuration. -/
theorem pathLimit_congr {c d : LocalConfig} (same : c.initialPathLimit = d.initialPathLimit)
    (p : List Event) : pathLimit c p = pathLimit d p := by
  unfold pathLimit
  rw [same]

/-- The path limit does not read the receive buffer or the key. -/
theorem cfgPath_indep (rb rb' : Usize) (key key' : Std.Array U8 32#usize) (v : IpVersion)
    (p : List Event) : cfgPath deviceMtu rb key v p = cfgPath deviceMtu rb' key' v p := by
  unfold cfgPath
  apply pathLimit_congr
  have first := tcpLocalConfigOf_path_limits rb deviceMtu key
  have second := tcpLocalConfigOf_path_limits rb' deviceMtu key'
  cases v
  · exact first.1.trans second.1.symm
  · exact first.2.trans second.2.symm

/-- `lowersPath` under every reading, read from the record's last log under
the reading the row matches. -/
theorem lowersPath_last (rb : Nat → Usize) (key : Std.Array U8 32#usize)
    {L : List (HostEv Msg)} {cs cs₀ : Nat → List (Inc Msg)} {nm : Nat}
    {init : List (Inc Msg)} {inc : Inc Msg}
    (hR : HostReads (tcpNamedConfigOf rb deviceMtu) key 0 tcpEndpointConfig L cs cookies)
    (hR₀ : HostReads (tcpNamedConfigOf rb deviceMtu) key 0 tcpEndpointConfig L cs₀ cookies)
    (named : nm ∈ names L) (selected : cs nm = init ++ [inc])
    (clean : Uniq.AllReopenClean (cs nm)) (listenClean : Uniq.AllListenStartClean (cs nm))
    (openFirst : Uniq.OpenFirst (subLog nm L))
    (live : ended inc.proto = false)
    (started : inc.proto ≠ [] ∨ ∃ e ∈ inc.own, e.isOpen = true) (limit : Nat) :
    lowersPath (tcpNamedConfigOf rb deviceMtu key) cs₀ L nm inc.pair limit =
      decide (fixedHeaderLen + leastDeviceMss ≤ limit ∧
        limit < cfgPath deviceMtu (rb nm) key (pairVersion inc.pair) inc.proto) := by
  have last : (cs nm).getLast? = some inc := by rw [selected]; simp
  have passiveFirst : Uniq.PassiveFirst (subLog nm L) := Uniq.passiveFirst_of_hostRules hR.2 nm
  rw [← lowersPath_hostReads_eq_any hR hR₀ named clean listenClean openFirst passiveFirst last live
    started inc.pair limit]
  have reads := hR.1 nm named
  have length : (subLog nm L).length = ((cs nm).map fun d => d.own.length).sum :=
    length_eq_own_sum reads
  unfold lowersPath
  rw [length, current_total (cs nm) last]
  rfl

end TcpLayerSizeRefusal
