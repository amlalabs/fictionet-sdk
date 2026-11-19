import IpRustCommit6

/-! # `transmit_fragments6` meets its contract

`transmit_fragments6_spec` discharges `IpRust.TransmitFragments6`
(`IpRustSendFragments6.lean`), the contract of `send6.Ip.transmit_fragments6`
for a send the host can fragment. The engine draws a free Identification
(`fresh_id6_spec`), finds the plan `Fragmentable6` names (`plan_for6_spec`),
and commits (`commit_fragments6_spec`): the frames it writes are the
planned fragments (`fragment_frame6_spec`), which `Fragments6` admits and
`Planned6` names (`planned_fragments6`); its charge is the storage the
spec's `sentFragments6` successor adds (`fragments6_storage`), so its room
check is that successor's `Fits`, the same for every choice on the plan
(`sentFragments6_fits_iff`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

set_option linter.unusedSimpArgs false

namespace IpRust

section Transmit6

variable {B : Type} (bytes : B → List U8)

/-- The storage of the spec's `sentFragments6` successor, with the oldest
`old` rows the history drops counted back: the old storage, each packet's
transmit queue row, the prefixes the history keeps of all but the first
`new` packets (with discovery on), the Identification taken and the route
cache as it becomes. -/
theorem fragments6_storage (cfg : IpSpec.Config) (m : IpSpec.Machine) (req : IpSpec.Send)
    (id : Nat) (packets : List (List UInt8)) (hop : List UInt8) (rs : List IpSpec.Route)
    (ys : List (engine.Sent B)) (life : Nat) (hmys : m.sent = ys.map (sentRow bytes life))
    (hy : ys.length ≤ cfg.historyRows) (old new : Nat)
    (hold : old = min (if cfg.discover6 = true then
      ys.length + packets.length - cfg.historyRows else 0) ys.length)
    (hnew : new = (if cfg.discover6 = true then
      ys.length + packets.length - cfg.historyRows else 0) - old) :
    (sentFragments6 cfg m req id packets hop rs).storage +
        ((ys.take old).map (fun p => 1 + (sentBytes bytes p).length)).sum +
        IpSpec.storageList (fun r => r.destination.length + r.gateway.length) m.routes =
      m.storage + (packets.map (fun p => 1 + (hop.length + p.length))).sum +
        (if cfg.discover6 = true then
          ((packets.drop new).map (fun p => 1 + min p.length (IpSpec.quoteRoom true))).sum
          else 0) +
        (1 + (IpSpec.Key.v6 req.source req.destination id).storage) +
        IpSpec.storageList (fun r => r.destination.length + r.gateway.length) rs := by
  have base := IpSpec.sentFragments6_storage_sum cfg m req id packets hop rs
  have sentSum : IpSpec.storageList (fun p => p.bytes.length) m.sent =
      (ys.map (fun p => 1 + (sentBytes bytes p).length)).sum := by
    rw [hmys, storageList_sum, List.map_map]; rfl
  have split : (ys.map (fun p => 1 + (sentBytes bytes p).length)).sum =
      ((ys.take old).map (fun p => 1 + (sentBytes bytes p).length)).sum +
        ((ys.drop old).map (fun p => 1 + (sentBytes bytes p).length)).sum := by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  have txSum : IpSpec.storageList (fun p => hop.length + p.length) packets =
      (packets.map (fun p => 1 + (hop.length + p.length))).sum := storageList_sum _ _
  have recSum : IpSpec.storageList (fun p => p.bytes.length) (m.record cfg true packets) =
      ((ys.drop old).map (fun p => 1 + (sentBytes bytes p).length)).sum +
        (if cfg.discover6 = true then
          ((packets.drop new).map (fun p => 1 + min p.length (IpSpec.quoteRoom true))).sum
          else 0) := by
    unfold IpSpec.Machine.record
    by_cases d : cfg.discover6 = true
    · simp only [↓reduceIte, d] at hold hnew ⊢
      have ly : (m.sent).length = ys.length := by rw [hmys, List.length_map]
      rw [IpSpec.keepNewest_split _ _ _ (by rw [ly]; exact hy)]
      simp only [List.length_map, ly, ← hold, ← hnew]
      rw [storageList_sum, List.map_append, List.sum_append, hmys, ← List.map_drop,
        List.map_map, ← List.map_drop, List.map_map]
      congr 1
      apply congrArg
      apply List.map_congr_left
      intro p _
      simp [sentRow, Nat.min_comm]
    · simp only [Bool.false_eq_true, ↓reduceIte, d] at hold hnew ⊢
      simp only [Nat.min_eq_left (Nat.zero_le _)] at hold
      rw [hold, List.drop_zero, ← sentSum]
      omega
  rw [sentSum, split, txSum, recSum] at base
  omega

/-- The engine after a send in fragments is related to the spec state of
`sentFragments6`: the frames queued, the history recorded, the
Identification taken for one MDL and the route cache as given. -/
theorem sentFragments6_rel {Q S F H : Usize} (s : engine.Ip B Q S F H) (m : IpSpec.Machine)
    (rel : Rel bytes s m) (req : IpSpec.Send) (id : Nat) (packets : List (List UInt8))
    (hop : List UInt8) (rs : List IpSpec.Route) (rts : types.Rows engine.Route H)
    (rc : fictionet_core.deque.Deque engine.Recent H)
    (ids : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20)
    (snt : fictionet_core.deque.Deque (engine.Sent B) H)
    (tx : fictionet_core.queue.Queue (engine.Frame B) Q) (v : U64)
    (hr : ∃ xs, RowsHolds rts xs ∧ rs = xs.map route)
    (oneRoute : (rs.map (fun r => (r.ipv6, r.destination, r.tos))).Nodup)
    (routeFamily : ∀ r ∈ rs, r.gateway.length = if r.ipv6 then 16 else 4)
    (hrec : ∃ xs, DequeProofs.Holds rc xs ∧
      m.recent ++ [(IpSpec.Key.v6 req.source req.destination id,
        m.now + (conf s.config Q S F H).mdl)] = xs.map (recentRow (conf s.config Q S F H).mdl) ∧
      xs.Pairwise (fun a b => a.at.val ≤ b.at.val) ∧ ∀ e ∈ xs, e.at.val ≤ s.now.val)
    (hids : EntropyProofs.Inv EntropySpec.Generator.chacha20 () ids ∧
      (EntropyProofs.view ids).seed = EntropyProofs.seedOf s.config.id_seed)
    (hsent : ∃ ys, DequeProofs.Holds snt ys ∧
      m.record (conf s.config Q S F H) true packets =
        ys.map (sentRow bytes (2 * (conf s.config Q S F H).mdl)) ∧
      ys.Pairwise (fun a b => a.at.val ≤ b.at.val) ∧ (∀ p ∈ ys, SentIn bytes p) ∧
      ∀ p ∈ ys, p.at.val ≤ s.now.val)
    (ht : ∃ xs, QueueProofs.Holds tx xs ∧
      m.transmitted ++ packets.map (fun p => ⟨hop, p⟩) = xs.map (frame bytes) ∧
      ∀ f ∈ xs, FrameIn bytes f)
    (hv : (sentFragments6 (conf s.config Q S F H) m req id packets hop rs).storage = v.val)
    (fit : (sentFragments6 (conf s.config Q S F H) m req id packets hop rs).Fits
      (conf s.config Q S F H)) :
    Rel bytes
      { s with routes := rts, recent := rc, ids := ids, sent := snt, transmitted := tx,
               storage := v }
      (sentFragments6 (conf s.config Q S F H) m req id packets hop rs) := by
  have life : max (conf s.config Q S F H).mdl 60000 = (conf s.config Q S F H).mdl := by
    simp only [conf]; omega
  exact
  { now := rel.now, ttl := rel.ttl, hopLimit := rel.hopLimit
    errorCredit := rel.errorCredit, errorSendCredit := rel.errorSendCredit
    sizes := rel.sizes, received := rel.received, transmitted := ht
    icmp := rel.icmp, delivered := rel.delivered, slots := rel.slots
    recent := by simpa only [sentFragments6, life] using hrec
    sent := hsent, paths := rel.paths, routes := hr
    failed := rel.failed, controls := rel.controls, errors := rel.errors
    storage := hv, fits := fit, distinct := rel.distinct
    oneRoute := oneRoute, onePath := rel.onePath, pathFamily := rel.pathFamily
    routeFamily := routeFamily, oneFailed := rel.oneFailed, freshSlots := rel.freshSlots
    zeroHeaders := rel.zeroHeaders, valid := rel.valid, issued := rel.issued, ids := hids }

end Transmit6

end IpRust

#print axioms IpRust.fragments6_storage
#print axioms IpRust.sentFragments6_rel
