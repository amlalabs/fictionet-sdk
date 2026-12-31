import LayerTcpAcceptance.OneSize

/-! # `tcpForm` with one size allows what `OneSize.Allowed` does

`allowed_iff`: on a host whose rows all have a receive buffer of `octets` octets, and whose settlements give a place no
other memory. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop

set_option autoImplicit false

namespace TcpLayerAcceptance.OneSize

variable {Message Secret : Type}

/-- Settlements that bring no memory leave every place the memory it started with. -/
theorem after_of_no_memory (config : TcpHostConfig) {l : List TcpSettleEv}
    (plain : ∀ e ∈ l, ∀ slot, e.fitted slot = none) : config.after l = config :=
  after_append_quiet (l := []) config plain

variable {octets : Usize} {deviceMtu : U32} {key : Std.Array U8 32#usize}

private theorem reads_iff {log : List (HostEv Message)} {cs : Nat → List (Inc Message)} {cookies : Option Cookie.Tag} :
    HostForm.HostReads (tcpNamedConfigOf (fun _ => octets) deviceMtu) key 0 tcpEndpointConfig log cs cookies ↔
      HostReads (tcpLocalConfigOf octets deviceMtu) key 0 tcpEndpointConfig log cs cookies := by
  have mss : (tcpNamedConfigOf (fun _ => octets) deviceMtu key).host.mmsSAtOpen =
      (tcpLocalConfigOf octets deviceMtu key).mmsSAtOpen := funext fun version => by cases version <;> rfl
  rw [HostForm.HostReads, mss]
  exact Iff.rfl

/-- With one size for all connections `tcpForm` allows what it allowed before sizes had names. -/
theorem allowed_iff (config : TcpHostConfig) (runs : Nat → Usize)
    (one : ∀ nm, config.receive_bytes nm = octets) (ofRow : ∀ nm, (config.places nm).runs = runs (nameRow nm))
    (cookieKey : Option TcpCookieKey) {l : List TcpSettleEv}
    (plain : ∀ e ∈ l, ∀ slot, e.fitted slot = none) :
    (tcpForm config key cookieKey deviceMtu).Allowed l ↔
      Allowed (tcpLocalConfigOf octets deviceMtu) key 0 tcpEndpointConfig (fun row => (runs row).val)
        (tcpCookieTags cookieKey) (SettledBefore l) (project l) ∧ SettleFlushTimeOk l := by
  have bytes : config.receive_bytes = fun _ => octets := funext one
  have places : config.runs = fun nm => (runs (nameRow nm)).val := funext fun nm => congrArg UScalar.val (ofRow nm)
  change (openResolutionForm (config.after l) deviceMtu key cookieKey (SettledBefore l)).Allowed (project l) ∧ _ ↔ _
  rw [after_of_no_memory config plain, openResolutionForm, bytes, places]
  simp only [formWithResolution, HostCalls.form, HostCalls.UnmatchedIcmpOk, HostCalls.HostChallengeThrottleOk,
    HostCalls.PathLimitOk, HostCalls.ReleaseClosesOk, HostCalls.HostSackedSkipOk, reads_iff]
  exact Iff.rfl

end TcpLayerAcceptance.OneSize
