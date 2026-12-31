import RfcFormTcpCalls.LastRules
import TcpSegment
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Frame.ToListen
import TcpLayer.Lemmas.Handshake.Host.Log.NonConnHandoff
import TcpLayer.Lemmas.Frame.Rows.Same
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Cookie.OpensInsert

/-! # The host log's records over an event of no connection -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs TcpLayerTopHandshakeHostLog

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeHostSpecs

variable {cookies : Option TcpProtoSpec.Cookie.Tag}

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

variable {M Bf Rn Rw Ow : Type}

/-- Insert a non-connection event while keeping the existing record reads and handoffs. -/
theorem hostReads_insert_non_conn {Secret : Type} {cfgOf : Secret → NamedConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {pre post : List (HostEv Msg)} {cs' : Nat → List (Inc Msg)} {he : HostEv Msg} {t : Nat}
    (hreads_p : HostReads cfgOf secret tolPpm cfg (pre ++ post) cs' cookies)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete pre)
    (closed : TcpLayerCookieOpens.OpensClosed pre)
    (hnc : ∀ nm x, he ≠ .conn nm x)
    (htime : he.time = some t)
    (hhost_le : ∀ a ∈ pre, ∀ ta, a.time = some ta → ta ≤ t)
    (hpost_ge : ∀ b ∈ post, ∀ tb, b.time = some tb → t ≤ tb)
    (eventOk : EvOk (cfgOf secret).host.mmsSAtOpen cs' pre he (cfgOf secret).host.dropListenSynFin
      (cookies.map fun tag => ⟨tag, (cfgOf secret).host.mmsR, cfg.diffserv⟩))
    (portInUse : ∀ t aw la, he = .refused t aw la .portInUse →
        ∃ nm ∈ HostForm.names pre, ∃ c evs,
          current (cs' nm) (HostForm.subLog nm pre).length = some (c, evs) ∧
          ended (proj (entries evs)) = false ∧
          phase c.agreed (proj (entries evs)) ≠ .synSent ∧
          phase c.agreed (proj (entries evs)) ≠ .synReceived ∧
          ((phase c.agreed (proj (entries evs)) = .start ∧ listens evs = true ∧
              ∃ aw', HostForm.awaitsAt nm pre = some aw' ∧ aw'.port = aw.port) ∨
           (phase c.agreed (proj (entries evs)) ≠ .start ∧ c.pair.localSocket.port = aw.port))) :
    HostReads cfgOf secret tolPpm cfg (pre ++ [he] ++ post) cs' cookies := by
  obtain ⟨hrec, hev_all, hopen_ok, huniq_tcb, hact_open, htoL, hpw, hho⟩ := hreads_p
  refine ⟨fun nm hnm => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [names_insert_non_conn _ post he hnc] at hnm
    rw [subLog_insert_non_conn nm _ post he hnc, hostStaleOffer_insert_non_conn cs' _ post he hnc,
      hostHandedOff_insert_non_conn _ post cs' he hnc complete]
    exact hrec nm hnm
  · intro i e hi
    by_cases hlt : i < pre.length
    · have hlt1 : i < (pre ++ [he]).length := by simp; omega
      rw [List.getElem?_append_left hlt1, List.getElem?_append_left hlt] at hi
      rw [List.take_append_of_le_length (by simp; omega), List.take_append_of_le_length (Nat.le_of_lt hlt)]
      have hi' : (pre ++ post)[i]? = some e := by rwa [List.getElem?_append_left hlt]
      have := hev_all i e hi'
      rwa [List.take_append_of_le_length (Nat.le_of_lt hlt)] at this
    · by_cases heq : i = pre.length
      · subst heq
        have hlt1 : pre.length < (pre ++ [he]).length := by simp
        rw [List.getElem?_append_left hlt1, List.getElem?_append_right (Nat.le_refl _)] at hi
        simp at hi; subst hi
        rw [List.take_append_of_le_length (by simp), List.take_left]
        exact eventOk
      · have hgt : pre.length + 1 ≤ i := by omega
        have hlen1 : (pre ++ [he]).length = pre.length + 1 := by simp
        rw [List.getElem?_append_right (by omega)] at hi
        rw [hlen1] at hi
        have hi' : (pre ++ post)[i - 1]? = some e := by
          rw [List.getElem?_append_right (by omega)]
          have : i - 1 - pre.length = i - (pre.length + 1) := by omega
          rwa [this]
        obtain ⟨htake1, htake2⟩ :=
          take_after_host_insert pre post he (i := i - 1) (by omega)
        rw [show i - 1 + 1 = i by omega] at htake1
        dsimp only [Option.map]
        rw [htake1, evOk_insert_non_conn cs' _ _ he e hnc, ← htake2]
        exact hev_all (i - 1) e hi'
  · constructor
    · intro i nm x hi hop j hj x'
      by_cases hlt : i < pre.length
      · have hlt1 : i < (pre ++ [he]).length := by simp; omega
        rw [List.getElem?_append_left hlt1, List.getElem?_append_left hlt] at hi
        have hi' : (pre ++ post)[i]? = some (.conn nm x) := by
          rwa [List.getElem?_append_left hlt]
        have hj_lt : j < pre.length := Nat.lt_trans hj hlt
        have hj1 : j < (pre ++ [he]).length := by simp; omega
        rw [List.getElem?_append_left hj1, List.getElem?_append_left hj_lt]
        have := hopen_ok.1 i nm x hi' hop j hj x'
        rwa [List.getElem?_append_left hj_lt] at this
      · by_cases heq : i = pre.length
        · subst heq
          have hlt1 : pre.length < (pre ++ [he]).length := by simp
          rw [List.getElem?_append_left hlt1, List.getElem?_append_right (Nat.le_refl _)] at hi
          simp at hi
          exact False.elim (hnc nm x hi)
        · have hlen1 : (pre ++ [he]).length = pre.length + 1 := by simp
          rw [List.getElem?_append_right (by omega), hlen1] at hi
          have hi' : (pre ++ post)[i - 1]? = some (.conn nm x) := by
            rw [List.getElem?_append_right (by omega)]
            have : i - 1 - pre.length = i - (pre.length + 1) := by omega
            rwa [this]
          by_cases hj_lt : j < pre.length
          · have hj1 : j < (pre ++ [he]).length := by simp; omega
            rw [List.getElem?_append_left hj1, List.getElem?_append_left hj_lt]
            have := hopen_ok.1 (i - 1) nm x hi' hop j (by omega) x'
            rwa [List.getElem?_append_left hj_lt] at this
          · by_cases hj_eq : j = pre.length
            · subst hj_eq
              have hj1 : pre.length < (pre ++ [he]).length := by simp
              rw [List.getElem?_append_left hj1, List.getElem?_append_right (Nat.le_refl _)]
              intro hcon; simp at hcon; exact hnc nm x' hcon
            · rw [List.getElem?_append_right (by omega), hlen1]
              have := hopen_ok.1 (i - 1) nm x hi' hop (j - 1) (by omega) x'
              rw [List.getElem?_append_right (by omega)] at this
              have hsub : j - 1 - pre.length = j - (pre.length + 1) := by omega
              rwa [hsub] at this
    · intro i t0 aw la hi
      by_cases hlt : i < pre.length
      · have hlt1 : i < (pre ++ [he]).length := by simp; omega
        rw [List.getElem?_append_left hlt1, List.getElem?_append_left hlt] at hi
        have hi' : (pre ++ post)[i]? = some (.refused t0 aw la .portInUse) := by
          rwa [List.getElem?_append_left hlt]
        rw [List.take_append_of_le_length (by simp; omega), List.take_append_of_le_length (Nat.le_of_lt hlt)]
        have := hopen_ok.2 i t0 aw la hi'
        rwa [List.take_append_of_le_length (Nat.le_of_lt hlt)] at this
      · by_cases heq : i = pre.length
        · subst heq
          have hlt1 : pre.length < (pre ++ [he]).length := by simp
          rw [List.getElem?_append_left hlt1, List.getElem?_append_right (Nat.le_refl _)] at hi
          simp at hi
          rw [List.take_append_of_le_length (by simp), List.take_left]
          exact portInUse t0 aw la hi
        · have hlen1 : (pre ++ [he]).length = pre.length + 1 := by simp
          rw [List.getElem?_append_right (by omega), hlen1] at hi
          have hi' : (pre ++ post)[i - 1]? = some (.refused t0 aw la .portInUse) := by
            rw [List.getElem?_append_right (by omega)]
            have : i - 1 - pre.length = i - (pre.length + 1) := by omega
            rwa [this]
          obtain ⟨htake1, htake2⟩ :=
            take_after_host_insert pre post he (i := i - 1) (by omega)
          rw [show i - 1 + 1 = i by omega] at htake1
          have hres := hopen_ok.2 (i - 1) t0 aw la hi'
          rw [htake2] at hres
          rw [htake1]
          obtain ⟨nm, hnm, c, evs, hcur, hend, hns, hnr, hdisj⟩ := hres
          refine ⟨nm, ?_, c, evs, ?_, hend, hns, hnr, ?_⟩
          · rwa [names_insert_non_conn _ _ he hnc]
          · rwa [subLog_insert_non_conn nm _ _ he hnc]
          · rcases hdisj with ⟨hph, hlis, aw', haw', hport⟩ | hne
            · left; exact ⟨hph, hlis, aw', by rwa [awaitsAt_insert_non_conn nm _ _ he hnc], hport⟩
            · right; exact hne
  · intro i nm₁ nm₂ p hne
    by_cases hle : i ≤ pre.length
    · rw [List.take_append_of_le_length (by simp; omega), List.take_append_of_le_length hle]
      have := huniq_tcb i nm₁ nm₂ p hne
      rwa [List.take_append_of_le_length hle] at this
    · have hlen1 : (pre ++ [he]).length = pre.length + 1 := by simp
      obtain ⟨htake1, htake2⟩ :=
        take_after_host_insert pre post he (i := i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at htake1
      rw [htake1, recordAt_insert_non_conn cs' _ _ he hnc nm₁,
        recordAt_insert_non_conn cs' _ _ he hnc nm₂, ← htake2]
      exact huniq_tcb (i - 1) nm₁ nm₂ p hne
  · intro i nm x t0 la b0 r0 p hi hx hp nm' hne
    by_cases hlt : i < pre.length
    · have hlt1 : i < (pre ++ [he]).length := by simp; omega
      rw [List.getElem?_append_left hlt1, List.getElem?_append_left hlt] at hi
      have hi' : (pre ++ post)[i]? = some (.conn nm x) := by
        rwa [List.getElem?_append_left hlt]
      rw [List.take_append_of_le_length (by simp; omega), List.take_append_of_le_length (Nat.le_of_lt hlt)] at hp ⊢
      have := hact_open i nm x t0 la b0 r0 p hi' hx
        (by rwa [List.take_append_of_le_length (Nat.le_of_lt hlt)]) nm' hne
      rwa [List.take_append_of_le_length (Nat.le_of_lt hlt)] at this
    · by_cases heq : i = pre.length
      · subst heq
        have hlt1 : pre.length < (pre ++ [he]).length := by simp
        rw [List.getElem?_append_left hlt1, List.getElem?_append_right (Nat.le_refl _)] at hi
        simp at hi
        exact False.elim (hnc nm x hi)
      · have hlen1 : (pre ++ [he]).length = pre.length + 1 := by simp
        rw [List.getElem?_append_right (by omega), hlen1] at hi
        have hi' : (pre ++ post)[i - 1]? = some (.conn nm x) := by
          rw [List.getElem?_append_right (by omega)]
          have : i - 1 - pre.length = i - (pre.length + 1) := by omega
          rwa [this]
        obtain ⟨htake1, htake2⟩ :=
          take_after_host_insert pre post he (i := i - 1) (by omega)
        rw [show i - 1 + 1 = i by omega] at htake1
        rw [htake1, subLog_insert_non_conn nm _ _ he hnc, ← htake2] at hp
        rw [htake1, recordAt_insert_non_conn cs' _ _ he hnc nm', ← htake2]
        exact hact_open (i - 1) nm x t0 la b0 r0 p hi' hx hp nm' hne
  · exact TcpLayerTopFrameToListen.toListenOk_same htoL
      (fun n hn => by rwa [names_insert_non_conn _ post he hnc] at hn) (fun _ _ => rfl)
  · rw [List.pairwise_append] at hpw
    rw [List.pairwise_append, List.pairwise_append]
    refine ⟨⟨hpw.1, List.pairwise_singleton _ _, fun a ha b hb ta tb hta htb => ?_⟩,
      hpw.2.1, fun a ha b hb ta tb hta htb => ?_⟩
    · rw [List.mem_singleton] at hb; subst hb
      rw [htime] at htb; cases htb
      exact hhost_le a ha ta hta
    · rcases List.mem_append.mp ha with ha' | ha'
      · exact hpw.2.2 a ha' b hb ta tb hta htb
      · rw [List.mem_singleton] at ha'; subst ha'
        rw [htime] at hta; cases hta
        exact hpost_ge b hb tb htb
  · exact ⟨(handOffsOk_insert_non_conn_iff _ post cs' he hnc complete).mpr hho.1,
      TcpLayerCookieOpens.cookieOpensOk_insert_non_conn hnc closed hho.2⟩

/-- Append a non-connection event that cannot be a port collision refusal. -/
theorem hostReads_snoc_non_conn {Secret : Type} {cfgOf : Secret → NamedConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {pre : List (HostEv Msg)} {cs : Nat → List (Inc Msg)} {he : HostEv Msg} {t : Nat}
    (reads : HostReads cfgOf secret tolPpm cfg pre cs cookies)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete pre)
    (nonConn : ∀ nm x, he ≠ .conn nm x)
    (time : he.time = some t)
    (preTime : ∀ a ∈ pre, ∀ ta, a.time = some ta → ta ≤ t)
    (eventOk : EvOk (cfgOf secret).host.mmsSAtOpen cs pre he (cfgOf secret).host.dropListenSynFin
      (cookies.map fun tag => ⟨tag, (cfgOf secret).host.mmsR, cfg.diffserv⟩))
    (noPortInUse : ∀ t aw la, he ≠ .refused t aw la .portInUse) :
    HostReads cfgOf secret tolPpm cfg (pre ++ [he]) cs cookies := by
  have source : HostReads cfgOf secret tolPpm cfg (pre ++ []) cs cookies := by
    simpa only [List.append_nil] using reads
  simpa only [List.append_nil] using
    hostReads_insert_non_conn source complete
      (TcpLayerCookieOpens.opensClosed_of reads.2.cookieOpensOk) nonConn time preTime
      (fun _ member => False.elim (List.not_mem_nil member)) eventOk
      (fun t aw la same => (noPortInUse t aw la same).elim)

end TcpLayerTopHandshakeHostSpecs
