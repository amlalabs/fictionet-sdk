import TcpLayer.Top.Assembly.Discharges.TimerRowUnsent.PlainCore

/-! # A segment that IP refused fits the path that TCP knows

`PlainOut.fits`: MMS_S bounds each segment (RFC 9293 3.7.1), and TCP probes for no longer path. A size refusal that lowers no
path limit names one that no path of TCP's has, or one the segment fits (`fits_of_kept`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopAssemblyDischarges

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {s' s'' : Tcp M Bf Rn Rw Ow}
  {cs cs' : Nat → List (Inc Msg)} {L : List (CallsEv Msg)} {ev queueEv : CallsEv Msg} {t : Nat} {at_ : Usize}
  {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc inc2 : Inc Msg} {tx : Tx}

theorem PlainOut.fits
    (out : PlainOut mem laws config key cookieKey deviceMtu s' s'' cs cs' L ev t at_ row row' init inc inc2 tx queueEv) :
    tx.bytes.length ≤
      pathLimit ((ownConfig (tcpNamedConfigOf config.receive_bytes deviceMtu) (slotRecordId at_ row) key).pathVersion
        (pairVersion inc.pair)) inc.proto := by
  obtain ⟨net, is, -, trace⟩ := (out.reads.1 _ out.matched.in_names).2.2.2.2.2.2.2.2 inc2 (by rw [out.step.cs'_nm]; simp)
  have version : net.version = pairVersion inc.pair := by
    rw [out.step.pair_eq] at is
    unfold network at is
    unfold pairVersion
    split at is <;> cases is <;> simp only [*] <;> rfl
  have sent := (trace.valid_trace.event_ok (show (inc.proto, Event.sent tx) ∈ withPrefix inc2.proto by
    rw [out.proto]; exact Uniq.mem_withPrefix_split _ _ _)).sent_ok.2.2.2.2.1
  simp only [mmsSFor, out.plain.probes, version] at sent
  omega

theorem fits_of_kept {cfgOf : Std.Array U8 32#usize → NamedConfig} {log : List (HostEv Msg)} {nm limit : Nat}
    (reads : HostReads cfgOf key 0 tcpEndpointConfig log cs (tcpCookieTags cookieKey)) (named : nm ∈ names log)
    (last : cs nm = init ++ [inc]) (kept : lowersPath (cfgOf key) cs log nm inc.pair limit = false)
    (fits : tx.bytes.length ≤ pathLimit (((cfgOf key).of nm).pathVersion (pairVersion inc.pair)) inc.proto) :
    limit < 48 ∨ tx.bytes.length ≤ limit := by
  unfold lowersPath at kept
  rw [TcpLayerSizeRefusal.length_eq_own_sum (reads.1 nm named),
    TcpLayerSizeRefusal.current_total (cs nm) (c := inc) (by simp [last])] at kept
  have kept := of_decide_eq_false kept
  change ¬ (20 + 28 ≤ limit ∧ limit < pathLimit _ inc.proto) at kept
  omega

end TcpLayerTopAssemblyDischarges
