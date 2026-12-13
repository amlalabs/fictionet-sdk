import RfcFormLinkStation

/-! # The clauses of `Link.Station.Step`, by name

As `LinkStep` (`Record/Clause/Calls.lean`), for the ARP station: one structure
per clause with more than four facts and witnesses, and `<clause>_iff`. -/

set_option autoImplicit false

open Machines Aeneas.Std
open Link Link.Station Link.Eth

namespace LinkStationStep

/-- The facts of `Link.Station.Step` at `.arp`, by name. -/
structure ArpReceive (c : Link.Station.Config) (q : Link.Station.State) (b : Bytes) (f : Frame) (t : Nat) (chk : Arp.OptionalChecks) (p : Arp.Packet)  (q' : Link.Station.State) : Prop where
  receives : Eth.Receives b (.ok f)
  recognized : c.recog.Recognizes f.dst
  hln : chk.hln = true
  parses : Arp.ofFrame f = some (.ok p)
  clock_le : q.clock ≤ t
  adds_or_unasked : (chk.adds = true ∨ ∀ a ∈ q.asked, a.1 ≠ p.spa)
  sender_ordinary : ¬ c.discardsSenderHw p
  next :
    q' = { q with
        table := (Arp.receiveWithLock lockMs t c.st chk q.table p).1
        owed := q.owed ++ ((Arp.receive c.st chk q.tbl p).2.map fun rp =>
          ⟨c.st, chk, q.tbl, (Arp.receive c.st chk q.tbl p).1, p, rp⟩).toList
        clock := t
        unanswered := q.unansweredAfter p.spa t (Arp.receiveWithLock lockMs t c.st chk q.table p).1 }

theorem arp_iff {c : Link.Station.Config} {q q' : Link.Station.State} {b : Bytes} {f : Frame} {t : Nat} {chk : Arp.OptionalChecks} {p : Arp.Packet} :
    Link.Station.Step c q (.arp b f t chk p) q' ↔ ArpReceive c q b f t chk p q' := by
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

/-- The facts of `Link.Station.Step` at `.reply`, by name. -/
structure ArpReply (c : Link.Station.Config) (q : Link.Station.State) (r : Request) (w : Bytes) (o : Owed) (rest : List Owed) (q' : Link.Station.State) : Prop where
  owed_eq : q.owed = o :: rest
  encodes : Arp.EthReplyEncodes o.st o.chk o.before o.after o.request o.reply r w
  next : q' = { q with owed := rest }

theorem reply_iff {c : Link.Station.Config} {q q' : Link.Station.State} {r : Request} {w : Bytes} :
    Link.Station.Step c q (.reply r w) q' ↔ ∃ o rest, ArpReply c q r w o rest q' := by
  constructor
  · rintro ⟨o, rest, h0, h1, h2⟩
    exact ⟨o, rest, ⟨h0, h1, h2⟩⟩
  · rintro ⟨o, rest, ⟨h0, h1, h2⟩⟩
    exact ⟨o, rest, h0, h1, h2⟩

/-- The facts of `Link.Station.Step` at `.request`, by name. -/
structure ArpRequest (c : Link.Station.Config) (q : Link.Station.State) (t : Nat) (target : Bytes) (p : Arp.Packet) (r : Request) (w : Bytes)  (q' : Link.Station.State) : Prop where
  clock_le : q.clock ≤ t
  not_broadcast : target ≠ [255, 255, 255, 255]
  not_multicast : (¬ ∃ a b c d : UInt8, target = [a, b, c, d] ∧ a.toNat / 16 = 14)
  encodes :
    (Arp.EthRequestEncodes c.st q.tbl etherTypeIPv4 target p r w ∨
        Arp.EthPollEncodes c.st q.tbl etherTypeIPv4 target p r w)
  spacing : Arp.RequestSpacing (((q.asked.filter (·.1 = target)).map (·.2)) ++ [t])
  next : q' = { q with
    asked := q.asked ++ [(target, t)]
    clock := t
    unanswered := q.unanswered ++ [(target, t)] }

theorem request_iff {c : Link.Station.Config} {q q' : Link.Station.State} {t : Nat} {target : Bytes} {p : Arp.Packet} {r : Request} {w : Bytes} :
    Link.Station.Step c q (.request t target p r w) q' ↔ ArpRequest c q t target p r w q' := by
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    exact ⟨h0, h1, h2, h3, h4, h5⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    exact ⟨h0, h1, h2, h3, h4, h5⟩


end LinkStationStep
