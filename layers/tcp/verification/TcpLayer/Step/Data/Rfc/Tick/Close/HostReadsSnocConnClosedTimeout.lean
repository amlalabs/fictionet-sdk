import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Extend
import TcpLayer.Lemmas.Recoverable.Step
import TcpLayer.Lemmas.Frame.ToListen
import TcpLayer.Lemmas.Cookie.NoRebuilt

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerUser (prefixes_snoc forall_snoc)
open TcpLayerTopDataRfc
open TcpLayerTopRecoverable

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRfcTickClose

variable {cookies : Option TcpProtoSpec.Cookie.Tag}

variable {Message : Type}

/-! ## `HostReads` snoc preservation for `.wire (.closed t .timeout)` -/

private theorem proto_extend_ct (c : Inc Message) (t : Nat) :
    (extendLast c (closeEv t .timeout)).proto = c.proto ++ [.closed t .timeout] := by
  unfold Conn.proto Conn.log extendLast closeEv
  rw [← List.append_assoc, TcpLayerTopDataRfc.entries_append, proj_append]
  rfl

/-- Lifting `HostReads` across `.wire (.closed t .timeout)` via
`TcpLayerTopRecoverable.hostReads_close`, given the extended log's endpoint
rules read with the host observations of `c` before the close. -/
theorem hostReads_snoc_conn_closed_timeout {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs cookies) {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc Message)} {c : Inc Message} (hcs : cs nm = pre ++ [c])
    {t : Nat}
    (ht : ∀ e ∈ L, ∀ ta, e.time = some ta → ta ≤ t)
    (ht_pre : ∀ r ∈ pre, ∀ last, r.proto.getLast? = some last → last.time ≤ t)
    (hlast_ok : ∀ net, network c.pair = some net →
      EndpointTraceUntimed cfgOf secret net tolPpm cfg c.agreed
        (entries (c.carried ++ c.own) ++ [.wire (.closed t .timeout)]) c.start.isReopened
        (hostStaleOffer L cs nm c) (hostHandedOff L cs nm c) (cookie := c.own.any Ev.isRebuilt))
    (complete : TcpLayerTopFrameToListen.HandOffsComplete L) :
    let tag : Tagged Message := ⟨none, none, closeEv t .timeout⟩
    HostReads cfgOf secret tolPpm cfg (L ++ [.conn nm tag])
      (csSnoc cs nm pre c (closeEv t .timeout)) cookies := by
  intro tag
  set c' := extendLast c (closeEv t .timeout) with hc'
  have hRec := hR.1 nm hnm
  rw [hcs] at hRec
  obtain ⟨net, hnet, hown_ok, -⟩ := hRec.incOk c (by simp)
  have hent' : entries c'.log = entries (c.carried ++ c.own) ++ [.wire (.closed t .timeout)] := by
    unfold Conn.log c' extendLast closeEv
    rw [← List.append_assoc, TcpLayerTopDataRfc.entries_append]; rfl
  have htr' : EndpointTraceUntimed cfgOf secret net tolPpm cfg c.agreed (entries c'.log)
      c.start.isReopened (hostStaleOffer L cs nm c) (hostHandedOff L cs nm c)
      (cookie := c'.own.any Ev.isRebuilt) := by
    rw [hent']
    exact (hlast_ok net hnet).cookie_eq (TcpLayerCookie.any_isRebuilt_snoc_entry c.own _).symm
  have before : c'.Ok cfgOf secret tolPpm cfg
      (hostStaleOffer L cs nm c) (hostHandedOff L cs nm c) := by
    refine ⟨net, hnet, fun ev hev => ?_, htr'⟩
    simp only [c', extendLast, List.mem_append, List.mem_singleton] at hev
    rcases hev with h1 | rfl
    · exact hown_ok ev h1
    · trivial
  have hre' : IncReopens cfgOf secret tolPpm (pre ++ [c']) := by
    apply incReopens_extendLast hnet hRec.2.1 hRec.2.2.1 hRec.2.2.2.1
    · exact htr'.2.2.2.2.1
    · rw [proto_extend_ct]
      exact TcpLayerTopHandshakeReclaim.sndState_snoc_closed c.agreed c.proto t .timeout ▸ rfl
    · intro z hz
      rw [proto_extend_ct] at hz
      simp at hz
    · intro r hr
      rw [proto_extend_ct] at hr
      simp at hr
    · intro r hr last hlast ev hev
      dsimp only [closeEv] at hev
      rw [proj_entries_closed] at hev
      simp only [List.mem_singleton] at hev
      subst hev
      exact ht_pre r hr last hlast
  have noReceive : ∀ r m, Entry.received r m ∉ entries [tag.ev] := by
    intro r m
    simp [tag, closeEv, entries]
  have after := incOk_snoc_no_receive hR hnm hcs tag noReceive complete before
  exact hostReads_close (cause := .timeout) hR hnm hcs (fun same => nomatch same) (fun _ same => nomatch same) ht
    complete (fun same => nomatch same) after hre'

#print axioms hostReads_snoc_conn_closed_timeout
end TcpLayerTopDataRfcTickClose
