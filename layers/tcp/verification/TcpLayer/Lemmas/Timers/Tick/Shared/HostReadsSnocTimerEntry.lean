import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.Step
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads
import TcpLayer.Lemmas.Timers.Tick.Shared.IncReopensExtendLast

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickRfc
open TcpLayerTopRecoverable (extendLast total total_cons total_append csSnoc
  names_append subLog_append subLog_take_length_le awaitsAt_snoc
  mem_subLog subLog_of_mem incAt_append incAt_pair_extend incAt_new
  key current_cons_ne current_key_extend current_last stateOf_congr
  linked_congr_last pairsLinked_congr_last evOk_congr hostReads_snoc proto_extendLast_eq HandoffIssChange)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerTopTimersTickShared

/-- Clean wrapper around `TcpLayerTopRecoverable.hostReads_snoc` for any non-OPEN, non-TxRx
timer/aux/close entry `e` (excluding `.toListenTimeout`, which uses `hostReads_snoc_reincarnate`). -/
theorem hostReads_snoc_timer_entry {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv Msg)} {cs : Nat → List (Inc Msg)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs)
    {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc Msg)} {c : Inc Msg} (hcs : cs nm = pre ++ [c])
    {t : Nat} (optPair : Option (Lookup.Pair AddressesRoutes.Address)) (e : Entry Msg)
    (ht : ∀ ev ∈ L, ∀ ta, ev.time = some ta → ta ≤ t)
    (hpair_opt : ∀ q, optPair = some q → q = c.pair)
    (he_t : e.time = t)
    (he_nopen : (Ev.entry e).isOpen = false)
    (he_ncall : (Ev.entry e).openCall = none)
    (he_naddr : (Ev.entry e).addressed = false)
    (he_nends : (Ev.entry e).ends = none)
    (he_nt : ∀ ev, e.event? = some ev → (∀ x, ev ≠ .sent x) ∧ (∀ r, ev ≠ .received r))
    (he_not_toListen : ∀ t0, e.event? ≠ some (.closed t0 .toListenTimeout))
    (he_evok : (∀ x m, e ≠ .received x m) ∧ (∀ t0 ie, e ≠ .icmp t0 ie) ∧
      (∀ t0 passive, e ≠ .wire (.closed t0 (.hardIcmp passive))))
    (hnext : ended (extendLast c (.entry e)).toConn.proto = true →
      nextStart (extendLast c (.entry e)).toConn = .fresh)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete L)
    (ordinary : ∀ u, e ≠ .wire (.closed u .handOff))
    (hok : (extendLast c (.entry e)).Ok cfgOf secret tolPpm cfg
      (hostStaleOffer (L ++ [.conn nm ⟨optPair, none, .entry e⟩])
        (csSnoc cs nm pre c (.entry e)) nm (extendLast c (.entry e)))
      (hostHandedOff (L ++ [.conn nm ⟨optPair, none, .entry e⟩])
        (csSnoc cs nm pre c (.entry e)) nm (extendLast c (.entry e)))) :
    HostReads cfgOf secret tolPpm cfg
      (L ++ [HostEv.conn nm ⟨optPair, none, .entry e⟩])
      (csSnoc cs nm pre c (.entry e)) := by
  have hrec_nm := hR.1 nm hnm
  have hpt : ∀ d ∈ pre, ∀ ev ∈ d.proto, ev.time ≤ t := by
    intro d hd
    have hmem : d ∈ cs nm := by rw [hcs]; exact List.mem_append_left _ hd
    have hev_le := ev_time_le_of_recReads hrec_nm (fun x hx ta hta => ht _ (mem_subLog hx) ta hta) d hmem
    exact proto_time_le_of_ev_time_le hev_le
  have hre_orig : IncReopens cfgOf secret tolPpm (pre ++ [c]) := by
    rw [← hcs]; exact hrec_nm.2.2.2.1
  have hlk_orig : Linked none ((pre ++ [c]).map Inc.toConn) := by
    rw [← hcs]; exact hrec_nm.2.1
  have hpl_orig : PairsLinked (pre ++ [c]) := by
    rw [← hcs]; exact hrec_nm.2.2.1
  have hre' : IncReopens cfgOf secret tolPpm (pre ++ [extendLast c (.entry e)]) :=
    incReopens_extendLast hre_orig hlk_orig hpl_orig hpt he_t he_nt he_not_toListen
      (fun net hnet => by
        obtain ⟨net', hnet', _, htr'⟩ := hok
        have : net' = net := Option.some.inj (hnet'.symm.trans hnet)
        subst this; exact htr'.2.2.2.2.1)
  have htag : TagOk c.pair ⟨optPair, none, .entry e⟩ :=
    ⟨hpair_opt, (fun h => by dsimp only at h; rw [he_naddr] at h; cases h),
     (fun _ _ _ h => by dsimp only at h; rw [he_nends] at h; cases h),
     (by dsimp only; rw [he_ncall]; trivial)⟩
  have hevok : ∀ cs0 P, EvOk cs0 P (.conn nm ⟨optPair, none, .entry e⟩) (cfgOf secret).dropListenSynFin := by
    intro cs0 P
    unfold EvOk
    cases he : e with
    | received x m => exact absurd he (he_evok.1 x m)
    | icmp t0 ie => exact absurd he (he_evok.2.1 t0 ie)
    | wire ev =>
      cases ev <;> try trivial
      case closed t0 cause =>
        cases cause <;> try trivial
        case hardIcmp passive => exact absurd he (he_evok.2.2 t0 passive)
    | _ => simp
  have htcb : ∀ p, p ∈ (stateOf (pre ++ [extendLast c (.entry e)]) (total pre + c.own.length + 1)
      (awaitsAt nm L)).tcbs →
      p ∈ (stateOf (pre ++ [c]) (total pre + c.own.length) (awaitsAt nm L)).tcbs := by
    intro p hp
    unfold stateOf at hp ⊢
    have hcur1 : current (pre ++ [extendLast c (.entry e)]) (total pre + c.own.length + 1) =
        some (extendLast c (.entry e), (extendLast c (.entry e)).log) := by
      have hlen_ext : (extendLast c (.entry e)).own.length = c.own.length + 1 := by simp [extendLast]
      simpa [Conn.log, hlen_ext, Nat.add_assoc] using current_last (extendLast c (.entry e)) pre
    have hcur0 : current (pre ++ [c]) (total pre + c.own.length) = some (c, c.log) :=
      current_last c pre
    rw [hcur1] at hp; rw [hcur0]
    have hph_eq : phase c.agreed (proj (entries (extendLast c (.entry e)).log)) =
        phase c.agreed (proj (entries c.log)) := by
      unfold extendLast Conn.log; dsimp only
      rw [← List.append_assoc, entries_snoc_entry, TcpLayerTopDataRfc.proj_append]
      cases he : e.event? with
      | none => simp [proj, he]
      | some ev =>
        simp only [proj, List.filterMap_cons, List.filterMap_nil, he]
        exact phase_snoc_nonTxRx c.agreed (proj (entries (c.carried ++ c.own))) ev (he_nt ev he)
    have hno_end : ended (proj (entries (extendLast c (.entry e)).log)) = false := by
      cases he1 : ended (proj (entries (extendLast c (.entry e)).log)) with
      | false => rfl
      | true => simp [he1] at hp
    have hno_end0 : ended (proj (entries c.log)) = false := by
      cases he0 : ended (proj (entries c.log)) with
      | false => rfl
      | true =>
        have he1 : ended (proj (entries (extendLast c (.entry e)).log)) = true := by
          unfold extendLast Conn.log; dsimp only
          rw [← List.append_assoc, entries_snoc_entry, TcpLayerTopDataRfc.proj_append]
          unfold Conn.log at he0
          cases he : e.event? with
          | none => simpa [proj, he] using he0
          | some ev =>
            simp only [proj, List.filterMap_cons, List.filterMap_nil, he]
            unfold ended at he0 ⊢
            unfold proj at he0
            rw [withPrefix_snoc_local, List.any_append, he0]; rfl
        rw [he1] at hno_end; cases hno_end
    have hlist_eq : listens (extendLast c (.entry e)).log = listens c.log := by
      unfold listens lastCall extendLast Conn.log; dsimp only
      rw [← List.append_assoc, entries_snoc_entry, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.filterMap_cons]
      cases e with
      | user t0 uc =>
        cases uc with
        | openActive _ _ _ => simp [Ev.openCall] at he_ncall
        | openPassive _ => simp [Ev.openCall] at he_ncall
        | _ => rfl
      | _ => rfl
    have hact_eq : activeOpen (extendLast c (.entry e)).log = activeOpen c.log := by
      unfold activeOpen lastCall extendLast Conn.log; dsimp only
      rw [← List.append_assoc, entries_snoc_entry, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.filterMap_cons]
      cases e with
      | user t0 uc =>
        cases uc with
        | openActive _ _ _ => simp [Ev.openCall] at he_ncall
        | openPassive _ => simp [Ev.openCall] at he_ncall
        | _ => rfl
      | _ => rfl
    change p ∈ (if ended (proj (entries (extendLast c (.entry e)).log)) then ⟨[], []⟩
      else if phase c.agreed (proj (entries (extendLast c (.entry e)).log)) == .start then
        if listens (extendLast c (.entry e)).log then match awaitsAt nm L with | some w => ⟨[], [w]⟩ | none => ⟨[], []⟩
        else if activeOpen (extendLast c (.entry e)).log then ⟨[c.pair], []⟩ else ⟨[], []⟩
      else ⟨[c.pair], []⟩ : Lookup.Records AddressesRoutes.Address).tcbs at hp
    rw [hno_end, hph_eq, hlist_eq, hact_eq] at hp
    change p ∈ (if ended (proj (entries c.log)) then ⟨[], []⟩
      else if phase c.agreed (proj (entries c.log)) == .start then
        if listens c.log then match awaitsAt nm L with | some w => ⟨[], [w]⟩ | none => ⟨[], []⟩
        else if activeOpen c.log then ⟨[c.pair], []⟩ else ⟨[], []⟩
      else ⟨[c.pair], []⟩ : Lookup.Records AddressesRoutes.Address).tcbs
    rw [hno_end0]
    exact hp
  have keepsSender : sndState c.agreed (extendLast c (.entry e)).proto = sndState c.agreed c.proto := by
    rw [show (extendLast c (.entry e)).proto = c.proto ++ proj [e] from proto_extendLast_eq c (.entry e)]
    cases read : e.event? with
    | none => simp [proj, read]
    | some ev =>
      rw [show proj [e] = [ev] by simp [proj, read]]
      exact sndState_snoc_nonTxRx c.agreed c.proto ev (he_nt ev read)
  exact hostReads_snoc hR hnm hcs ⟨optPair, none, .entry e⟩ ht (by simp [Ev.time, he_t])
    htag he_nopen he_ncall hevok hnext htcb complete
    (fun u same => ordinary u (Ev.entry.inj same))
    (HandoffIssChange.of_eq (congrArg SndState.iss keepsSender)) hok hre'

#print axioms hostReads_snoc_timer_entry
end TcpLayerTopTimersTickShared
