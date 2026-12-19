import Mathlib

/-!
Blind restatement of Nicomachus, *Introduction to Arithmetic* I.16 (Hoche 1866, pp. 39-43),
written from the Greek alone, to cross-check an independent formalization.
-/

namespace OldestOpen.Nicomachus.Blind

/-- The "parts" (μέρη) of `n`: every number less than `n` that measures it
("πάνθ', ὅσα ἐνδέχεται ἐν αὐτῷ εἶναι, μέρη", I.16.1; for 6: ἥμισυ, τρίτον, ἕκτον = γ, β, α). -/
def parts (n : ℕ) : Finset ℕ := (Finset.Ico 1 n).filter (fun d => d ∣ n)

/-- Nicomachus I.16.1: "ὅταν οὖν ἀριθμὸς πάνθ', ὅσα ἐνδέχεται ἐν αὐτῷ εἶναι, μέρη συναχθέντα
καὶ συγκεφαλαιωθέντα ἐν συγκρίσει τῇ πρὸς ἑαυτὸν ἔχων μήτε ὑπερβάλλῃ τῷ πλήθει αὐτὰ μήτε
ὑπερβάλληται ὑπ' αὐτῶν, τότε ὁ τοιοῦτος τέλειος κυρίως λέγεται, ὁ τοῖς ἑαυτοῦ μέρεσιν ἶσος ὤν."
A (positive) number equal to the sum of its own parts. -/
def IsPerfect (n : ℕ) : Prop := 0 < n ∧ ∑ d ∈ parts n, d = n

/-- Nicomachus I.16.3: "καὶ παρέπεται αὐτοῖς μίαν παρὰ μίαν εἰς ἑξάδα ἢ ὀγδοάδα καταλήγειν
καὶ πάντως εἶναι ἐν ἀρτίοις." Every perfect number is even. -/
def AllPerfectEven : Prop := ∀ n : ℕ, IsPerfect n → Even n

/-- Nicomachus I.16.4: "... καὶ ὁ γινόμενος τέλειος ἔσται, καὶ τοῦτο μέχρις ἀπείρου·
παραπλησίως πάντας ἑξῆς ἀπογεννήσεις τοὺς τελείους μηδενὸς παραλειπομένου."
Read as: there are infinitely many perfect numbers. -/
def InfinitelyManyPerfect : Prop := Set.Infinite {n : ℕ | IsPerfect n}

end OldestOpen.Nicomachus.Blind
