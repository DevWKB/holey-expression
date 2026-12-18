-- The script is loaded outside the cabal components, so it names the
-- extensions it needs, for fourmolu as much as for GHCi.
{-# LANGUAGE ImportQualifiedPost #-}
{-# LANGUAGE OverloadedStrings #-}

{- |
Module      : Breakdown
Description : The matcher outcomes of genWithViews, and their views

An experiment: the matcher views of 'genWithViews', grouped by where
their schema is ambiguous, by outcome (failures by the kind of their
message), by fold and end of input, and by outcome and view kind with the
shape of the views; then the views with several empty holes, and how many
of them differ from their schema. Load it with
@stack ghci holeyexp:test:holey-expression-test@, then
@:add .claude/skills/generator-stats/Stats.hs@ and this file, and run
'main'. The README gives the commands.
-}
module Breakdown (main) where

{- FOURMOLU_DISABLE -}
import Data.HoleyExp.Text         (HExp,
                                   IncResult (..),
                                   Text,
                                   allHoles,
                                   ambiguousHoles,
                                   emptyHoles)
import Data.List                  (sortOn)
import Data.Map.Strict            qualified as Map
import Data.Ord                   (Down (Down))
import Data.Text                  qualified as DT
import Data.Text.IO               qualified as DTIO
import Stats                      (samples)
import Test.Helpers               (FoldChoice,
                                   MatchedView (..),
                                   ViewOrigin (..),
                                   firstEmptyAmbiguous,
                                   genWithViews,
                                   hasEmptyRun)
import Text.Printf                (printf)
{- FOURMOLU_ENABLE -}

-- | The kind of a match outcome: partial, done, or the failure message cut
-- to the words that name its kind (no hole index, no quoted text).
outcomeKind :: IncResult Text Text -> Text
outcomeKind IncPartial{} = "partial"
outcomeKind IncDone{} = "done"
outcomeKind (IncFail _ _ _ message) =
    "failed: " <> DT.unwords (takeWhile plainWord (take 4 kindWords))
  where
    -- The message's words, without a leading "hole <index>:".
    kindWords :: [Text]
    kindWords = case DT.words (DT.pack message) of
        ("hole" : _ : laterWords) -> laterWords
        messageWords -> messageWords

    -- Whether a word names the kind rather than quoting text or an index.
    plainWord :: Text -> Bool
    plainWord word = not (DT.any (`elem` ("\"0123456789" :: String)) word)

-- | The matched views of a sample, each with its expression.
matchedPairs
    :: [(ViewOrigin, HExp Text Text)] -> [(MatchedView, HExp Text Text)]
matchedPairs originsAndViews =
    [ (matchedView, expression)
    | (Matched matchedView, expression) <- originsAndViews
    ]

-- | The values of a list grouped by a key, most frequent key first.
groupedBy :: (value -> Text) -> [value] -> [(Text, [value])]
groupedBy keyOf values =
    sortOn
        (Down . length . snd)
        ( Map.toList
            ( Map.fromListWith
                (flip (<>))
                [(keyOf value, [value]) | value <- values]
            )
        )

-- | A count as a share of a total, in percent.
percentOf :: Int -> Int -> Double
percentOf part whole = 100 * fromIntegral part / fromIntegral (max 1 whole)

-- | The mean of some counts; 0 for none.
mean :: [Int] -> Double
mean counts = fromIntegral (sum counts) / fromIntegral (max 1 (length counts))

-- | Prints, for each group of matched views: its count and share.
printShares :: (MatchedView -> Text) -> [(MatchedView, HExp Text Text)] -> IO ()
printShares keyOf pairs =
    mapM_
        ( \(key, members) ->
            printf
                "%5d %5.1f%%  %s\n"
                (length members)
                (percentOf (length members) (length pairs))
                (DT.unpack key)
        )
        (groupedBy (keyOf . fst) pairs)

-- | Prints, for each outcome and view kind: the count, the share of views
-- equal to their schema, with no hole, and with an empty hole, and the
-- mean holes of the view against those of its schema.
printShapes :: [(MatchedView, HExp Text Text)] -> IO ()
printShapes pairs = mapM_ printGroup (groupedBy groupKey pairs)
  where
    -- The outcome and view kind of a matched view.
    groupKey :: (MatchedView, HExp Text Text) -> Text
    groupKey (matchedView, _) =
        DT.justifyLeft 34 ' ' (outcomeKind (matchedResult matchedView))
            <> DT.pack (show (matchedKind matchedView))

    -- The line of one group.
    printGroup :: (Text, [(MatchedView, HExp Text Text)]) -> IO ()
    printGroup (key, members) =
        printf
            ( "%s %5d  =schema %3.0f%%  noHole %3.0f%%  empty %3.0f%%"
                <> "  holes %.1f / %.1f\n"
            )
            (DT.unpack key)
            (length members)
            (share sameAsSchema)
            (share (null . allHoles . snd))
            (share (not . null . emptyHoles . snd))
            (mean (map (length . allHoles . snd) members))
            (mean (map (length . allHoles . matchedSchema . fst) members))
      where
        -- The share of the group that passes a test.
        share :: ((MatchedView, HExp Text Text) -> Bool) -> Double
        share test = percentOf (length (filter test members)) (length members)

    -- Whether a view equals the schema it came from.
    sameAsSchema :: (MatchedView, HExp Text Text) -> Bool
    sameAsSchema (matchedView, expression) =
        expression == matchedSchema matchedView

-- | Prints how many matched views pass a test, and how many of those are
-- new: differ from their schema.
printNew
    :: String
    -> (HExp Text Text -> Bool)
    -> [(MatchedView, HExp Text Text)]
    -> IO ()
printNew label test pairs =
    printf
        "%-16s all %4d  new %4d  of %d\n"
        label
        (length passing)
        (length (filter isNew passing))
        (length pairs)
  where
    -- The matched views that pass the test.
    passing :: [(MatchedView, HExp Text Text)]
    passing = filter (test . snd) pairs

    -- Whether a view differs from its schema.
    isNew :: (MatchedView, HExp Text Text) -> Bool
    isNew (matchedView, expression) =
        expression /= matchedSchema matchedView

-- | Prints every breakdown over 4000 samples of 'genWithViews'.
main :: IO ()
main = do
    originsAndViews <- samples 4000 genWithViews
    let
        -- The matched views, with their expressions.
        pairs :: [(MatchedView, HExp Text Text)]
        pairs = matchedPairs originsAndViews

        -- A matched view's fold and whether the end of input was signalled.
        foldAndFinish :: MatchedView -> Text
        foldAndFinish matchedView =
            DT.unwords
                [ DT.justifyLeft 11 ' ' (DT.pack (show foldChoice))
                , if matchedFinished matchedView then "finished" else "open    "
                , outcomeKind (matchedResult matchedView)
                ]
          where
            -- The fold the match read its holes with.
            foldChoice :: FoldChoice
            foldChoice = matchedFold matchedView

        -- Whether a matched view's schema has an ambiguous hole, and
        -- whether it is the first empty hole.
        ambiguity :: MatchedView -> Text
        ambiguity matchedView
            | firstEmptyAmbiguous schema = "ambiguous first empty hole"
            | null (ambiguousHoles schema) = "unambiguous"
            | otherwise = "ambiguous later empty hole"
          where
            -- The schema matched on.
            schema :: HExp Text Text
            schema = matchedSchema matchedView
    printf
        "matcher views: %d of %d samples\n"
        (length pairs)
        (length originsAndViews)
    DTIO.putStrLn "== schemas"
    printShares ambiguity pairs
    DTIO.putStrLn "== outcome kinds"
    printShares (outcomeKind . matchedResult) pairs
    DTIO.putStrLn "== by fold, end of input and outcome"
    printShares foldAndFinish pairs
    DTIO.putStrLn "== view shapes by outcome and view kind"
    printShapes pairs
    DTIO.putStrLn "== views with several empty holes (new: not the schema)"
    printNew "2+ empty holes" ((>= 2) . length . emptyHoles) pairs
    printNew "an empty run" hasEmptyRun pairs
