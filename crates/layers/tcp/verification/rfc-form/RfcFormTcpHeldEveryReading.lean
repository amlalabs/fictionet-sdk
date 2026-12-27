import RfcFormTcpHeldReadback

/-! # What every reading of a host log holds -/

open Machines
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpProtoSpec
namespace HostCalls
namespace Uniq

/-! ## Every reading of a host log -/

theorem mem_subLog {Message : Type} {nm : Nat} {x : Tagged Message} :
    ∀ {L : List (HostEv Message)}, x ∈ subLog nm L → HostEv.conn nm x ∈ L
  | [], h => by cases h
  | e :: rest, h => by
    cases e with
    | conn n y =>
      simp only [subLog] at h
      split at h
      · rename_i same
        subst same
        rcases List.mem_cons.mp h with h | h
        · rw [h]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_subLog h)
      · exact List.mem_cons_of_mem _ (mem_subLog h)
    | _ => exact List.mem_cons_of_mem _ (mem_subLog (by simpa [subLog] using h))

theorem subLog_index {Message : Type} {nm : Nat} :
    ∀ {L : List (HostEv Message)} {k : Nat} {x : Tagged Message}, (subLog nm L)[k]? = some x →
      ∃ i, L[i]? = some (.conn nm x) ∧ (subLog nm (L.take i)).length = k
  | [], _, _, h => by simp [subLog] at h
  | e :: rest, k, x, h => by
    cases e with
    | conn n y =>
      by_cases same : n = nm
      · subst same
        simp only [subLog, ↓reduceIte] at h
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h
          subst h
          exact ⟨0, rfl, by simp [subLog]⟩
        | succ k =>
          obtain ⟨i, atI, len⟩ := subLog_index (L := rest) (by simpa using h)
          exact ⟨i + 1, by simpa using atI, by simp [subLog, len]⟩
      · simp only [subLog, same, ↓reduceIte] at h
        obtain ⟨i, atI, len⟩ := subLog_index (L := rest) h
        exact ⟨i + 1, by simpa using atI, by simp [subLog, same, len]⟩
    | _ =>
      obtain ⟨i, atI, len⟩ := subLog_index (L := rest) (by simpa [subLog] using h)
      exact ⟨i + 1, by simpa using atI, by simpa [subLog] using len⟩

/-- MUST-41 as `IncHostOpenOk` reads it: a passive OPEN is its record's first
event. -/
theorem passiveFirst_of_hostRules {mmsS : TcpProtoSpec.IpVersion → Nat} {Message : Type} {L : List (HostEv Message)}
    {cs : Nat → List (Inc Message)} {dropSynFin : Bool} {cookies : Option Cookie.Keyed}
    (rules : HostRules mmsS L cs dropSynFin cookies) (nm : Nat) :
    PassiveFirst (subLog nm L) := by
  intro k x t la atK call
  obtain ⟨i, atI, len⟩ := subLog_index atK
  by_contra nonzero
  obtain ⟨y, inPrefix⟩ : ∃ y, y ∈ subLog nm (L.take i) := by
    cases h : subLog nm (L.take i) with
    | nil => rw [h] at len; simp at len; omega
    | cons y _ => exact ⟨y, List.mem_cons_self⟩
  obtain ⟨j, atJ⟩ := List.mem_iff_getElem?.mp (mem_subLog inPrefix)
  have inside := (List.getElem?_eq_some_iff.mp atJ).1
  rw [List.getElem?_take] at atJ
  simp only [List.length_take] at inside
  have below : j < i := by omega
  simp only [below, ↓reduceIte] at atJ
  exact rules.2.1.1 i nm x atI ⟨t, la, call⟩ j below y atJ

theorem current_mem {Message : Type} :
    ∀ (zs : List (Inc Message)) (k : Nat) (c : Inc Message) (l : List (Ev Message)),
      current zs k = some (c, l) → c ∈ zs ∧ l <+: c.log
  | [], _, _, _, h => by cases h
  | [z], k, c, l, h => by
      simp only [current, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨List.mem_cons_self, ⟨z.own.drop k, by simp [Conn.log]⟩⟩
  | z :: w :: rest, k, c, l, h => by
      simp only [current] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨List.mem_cons_self, ⟨z.own.drop k, by simp [Conn.log]⟩⟩
      · obtain ⟨member, prefix_⟩ := current_mem (w :: rest) _ c l h
        exact ⟨List.mem_cons_of_mem _ member, prefix_⟩

/-- A hard ICMP close back to LISTEN reads the record's latest OPEN as
passive (`HardIcmpCloseOk`), so a record opened actively has none. -/
theorem activeNoPassiveIcmp_of_hostReads {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {cookies : Option Cookie.Tag}
    {L : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    (reads : HostReads cfgOf secret tolPpm cfg L cs cookies) {nm : Nat} (named : nm ∈ names L)
    (openFirst : OpenFirst (subLog nm L)) : ActiveNoPassiveIcmp (subLog nm L) := by
  intro x₀ t₀ la₀ b₀ r₀ first call x member t closeEv
  obtain ⟨i, atI⟩ := List.mem_iff_getElem?.mp (mem_subLog member)
  have rule := reads.2.1 i _ atI
  simp only [EvOk, closeEv] at rule
  obtain ⟨tag, e, c, evs, -, -, now, -, -, -, -, -, passive, -⟩ := rule
  obtain ⟨inCs, prefix_⟩ := current_mem _ _ c evs now
  obtain ⟨j, atJ⟩ := List.mem_iff_getElem?.mp inCs
  have passive := ((Bool.and_eq_true _ _).mp passive).1
  unfold openedPassively at passive
  obtain ⟨t', call', inEntries, read⟩ := lastCall_some (beq_iff_eq.mp passive)
  cases call' <;> simp at read
  case openPassive la =>
    obtain ⟨y, firstY, eq⟩ := open_events_first (reads.1 nm named) openFirst
      (passiveFirst_of_hostRules reads.2 nm) j c atJ _
      (prefix_.subset (user_entry_mem
        (fun m => rebuilt_call_not_mem (reads.1 nm named) atJ (prefix_.subset m)) inEntries)) rfl
    rw [first] at firstY
    obtain rfl := Option.some.inj firstY
    rw [call] at eq
    cases eq

/-- `ToListenOk` for one record of a reading. -/
theorem returnsToListen_of_hostReads {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {cookies : Option Cookie.Tag} {L : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    (reads : HostReads cfgOf secret tolPpm cfg L cs cookies) {nm : Nat} (named : nm ∈ names L) :
    ReturnsToListen (cs nm) :=
  reads.2.2.2.2.2.1 nm named

/-- What a record holds after the whole log is the same in every reading of
it, when every accepted active OPEN is its record's first event and names its
local address, given that each record's last log in the first reading has
ended, is in LISTEN with no protocol event, or holds its own pair as a TCB,
and its reopen and LISTEN logs are clean. So an ICMP error is set aside
(RFC 9293 §3.9.2.2, MUST-54) in every reading or in none. -/
theorem recordAt_every_reading {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {cookies : Option Cookie.Tag}
    {L : List (HostEv Message)} {cs ds : Nat → List (Inc Message)}
    (left : HostReads cfgOf secret tolPpm cfg L cs cookies) (right : HostReads cfgOf secret tolPpm cfg L ds cookies)
    (clean : ∀ nm ∈ names L, AllReopenClean (cs nm) ∧ AllListenStartClean (cs nm))
    (openFirst : ∀ nm, OpenFirst (subLog nm L))
    (readLocal : ∀ nm x, HostEv.conn nm x ∈ L → ∀ t la b r op,
      x.ev = .entry (.user t (.openActive la b r)) → x.opens = some op → ∃ a, la = some a)
    (canon : ∀ nm ∈ names L, ∀ c, (cs nm).getLast? = some c →
      ended c.proto = true ∨ (c.proto = [] ∧ listens c.log = true) ∨ tcbsOf c = [c.pair])
    {nm : Nat} (named : nm ∈ names L) : recordAt ds L nm = recordAt cs L nm := by
  have readsX := left.1 nm named
  have readsY := right.1 nm named
  have readLocalNm : ∀ x ∈ subLog nm L, ∀ t la b r op,
      x.ev = .entry (.user t (.openActive la b r)) → x.opens = some op → ∃ a, la = some a :=
    fun x member => readLocal nm x (mem_subLog member)
  by_cases none : proj (entries ((subLog nm L).map Tagged.ev)) = []
  · exact (recordAt_no_protocol_eq named left right none readLocalNm).symm
  · obtain ⟨c, lastC⟩ : ∃ c, (cs nm).getLast? = some c := by
      obtain ⟨⟨c0, rest, eq, -⟩, -⟩ := readsX
      exact ⟨(cs nm).getLast (by rw [eq]; simp), List.getLast?_eq_some_getLast _⟩
    obtain ⟨d, lastD⟩ : ∃ d, (ds nm).getLast? = some d := by
      obtain ⟨⟨d0, rest, eq, -⟩, -⟩ := readsY
      exact ⟨(ds nm).getLast (by rw [eq]; simp), List.getLast?_eq_some_getLast _⟩
    obtain ⟨tcbs, listening⟩ := last_holds_eq readsX readsY (clean nm named).1 (clean nm named).2
      (returnsToListen_of_hostReads left named) (returnsToListen_of_hostReads right named)
      (openFirst nm) (passiveFirst_of_hostRules left.2 nm)
      (activeNoPassiveIcmp_of_hostReads left named (openFirst nm)) readLocalNm
      none lastC lastD (canon nm named c lastC)
    have eta (r : Lookup.Records Address) : r = ⟨r.tcbs, r.listening⟩ := rfl
    rw [eta (recordAt ds L nm), eta (recordAt cs L nm), recordAt_tcbs readsY lastD, recordAt_tcbs readsX lastC, tcbs,
      recordAt_listening readsY lastD, recordAt_listening readsX lastC, listening]

end Uniq
end HostCalls
end TcpProtoSpec
