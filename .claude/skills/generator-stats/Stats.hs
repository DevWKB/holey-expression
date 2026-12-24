-- The script is loaded outside the cabal components, so it names the
-- extensions it needs, for fourmolu as much as for GHCi.
{-# LANGUAGE ImportQualifiedPost #-}
{-# LANGUAGE OverloadedStrings #-}

{- |
Module      : Stats
Description : What the holeyexp generators produce

Distribution reports for the holeyexp generators, so that drift toward
trivial data shows. Load it with
@stack ghci holeyexp:test:holey-expression-test@, then
@:add .claude/skills/generator-stats/Stats.hs@, and run 'main' (every
generator of "Test.QuickCheck.HExp") or 'views' (the expressions of
'genWithViews').
-}
module Stats (main, views, report, samples) where

{- FOURMOLU_DISABLE -}
import Data.HoleyExp.HExpInternal qualified as I
import Data.HoleyExp.Text
import Data.List                  (nub)
import Data.List.NonEmpty         qualified as NE
import Data.Text                  qualified as DT
import Data.Text.IO               qualified as DTIO
import Test.Helpers               (MatchInputSource (..),
                                   MatchRun (..),
                                   MatchedView (..),
                                   ViewKind (..),
                                   ViewOrigin (..),
                                   chunkTexts,
                                   genWithViews,
                                   runHasRandomFold)
import Test.QuickCheck            (Gen,
                                   generate,
                                   resize)
import Test.QuickCheck.HExp       (genHExp,
                                   genLinear,
                                   genLinearDelimited,
                                   genPluggedHExp,
                                   genReachable,
                                   genSomePluggedHExp)
import Text.Printf                (printf)
{- FOURMOLU_ENABLE -}

-- | @sampleCount@ values of a generator over sizes 0 to 99, as a 100-test
-- run uses. @value@ is the generated type.
samples :: Int -> Gen value -> IO [value]
samples sampleCount generator =
    generate
        ( mapM
            (\sampleNumber -> resize (sampleNumber `mod` 100) generator)
            [0 .. sampleCount - 1]
        )

-- | The hole indices of an expression's structure, in order, repeats
-- included.
holeOccurrences :: HExp Text Text -> [HoleIndex]
holeOccurrences (I.HExp structure _) = I.holeIndices structure

-- | The length of each run of holes.
runLengths :: HExp Text Text -> [Int]
runLengths (I.HExp structure _) = map NE.length (I.holeRuns structure)

-- | The fillings of the filled and plugged holes.
fillingTexts :: HExp Text Text -> [Text]
fillingTexts expression =
    [ filling
    | holeIndex <- filledHoles expression
    , Just filling <- [fillingInHole expression holeIndex]
    ]
        <> [ filling
           | holeIndex <- pluggedHoles expression
           , Just filling <- [holePlug expression holeIndex]
           ]

-- | @part@ as a percentage of @total@, padded to a column. An empty total
-- counts as one, so that it gives 0%.
percentOf :: Int -> Int -> Text
percentOf part total = DT.pack (printf "%5.1f%%" percentage)
  where
    -- The share, in percent.
    percentage :: Double
    percentage = 100 * fromIntegral part / fromIntegral (max 1 total)

-- | The names of the histogram buckets, in order.
bucketNames :: [Text]
bucketNames = ["0", "1", "2-3", "4-7", "8-15", "16-31", "32+"]

-- | The histogram bucket of a count.
sizeBucket :: Int -> Text
sizeBucket count
    | count == 0 = "0"
    | count == 1 = "1"
    | count <= 3 = "2-3"
    | count <= 7 = "4-7"
    | count <= 15 = "8-15"
    | count <= 31 = "16-31"
    | otherwise = "32+"

-- | The share of counts in each bucket.
histogram :: [Int] -> Text
histogram counts =
    DT.unwords
        [ bucketName <> ":" <> percentOf (inBucket bucketName) (length counts)
        | bucketName <- bucketNames
        ]
  where
    -- How many counts fall in a bucket.
    inBucket :: Text -> Int
    inBucket bucketName =
        length (filter ((== bucketName) . sizeBucket) counts)

-- | Whether an expression has an empty, a filled and a plugged hole.
hasAllKinds :: HExp Text Text -> Bool
hasAllKinds expression =
    not (null (emptyHoles expression))
        && not (null (filledHoles expression))
        && not (null (pluggedHoles expression))

-- | Prints a labelled line of a report, the label padded to a column.
reportLine :: Text -> Text -> IO ()
reportLine label value =
    DTIO.putStrLn ("  " <> DT.justifyLeft 19 ' ' label <> value)

-- | Prints the distribution report of a sample, under a title.
report :: Text -> [HExp Text Text] -> IO ()
report title expressions = do
    let
        -- How many expressions the sample holds.
        sampleSize :: Int
        sampleSize = length expressions

        -- The share of the sample that has a property.
        shareWith :: (HExp Text Text -> Bool) -> Text
        shareWith property =
            percentOf (length (filter property expressions)) sampleSize

        -- The histogram of a count taken from each expression.
        histogramOf :: (HExp Text Text -> Int) -> Text
        histogramOf countOf = histogram (map countOf expressions)

        -- The length of an expression's rendered text, holes left out.
        textLength :: HExp Text Text -> Int
        textLength = DT.length . renderWith FilledAsPlugged (const "")
    DTIO.putStrLn ("== " <> title)
    reportLine "hole occurrences" (histogramOf (length . holeOccurrences))
    reportLine
        "distinct indices"
        (histogramOf (length . nub . holeOccurrences))
    reportLine "empty holes" (histogramOf (length . emptyHoles))
    reportLine "filled holes" (histogramOf (length . filledHoles))
    reportLine "plugged holes" (histogramOf (length . pluggedHoles))
    reportLine "has empty" (shareWith (not . null . emptyHoles))
    reportLine "has filled" (shareWith (not . null . filledHoles))
    reportLine "has plugged" (shareWith (not . null . pluggedHoles))
    reportLine "has all three" (shareWith hasAllKinds)
    reportLine "run length >= 2" (shareWith (any (>= 2) . runLengths))
    reportLine
        "chunk lengths"
        (histogram (map DT.length (concatMap chunkTexts expressions)))
    reportLine
        "filling lengths"
        (histogram (map DT.length (concatMap fillingTexts expressions)))
    reportLine "total text length" (histogramOf textLength)

-- | Reports on 1000 samples of each generator of "Test.QuickCheck.HExp".
main :: IO ()
main = do
    let
        -- Reports on 1000 samples of one generator.
        reportOn :: Text -> Gen (HExp Text Text) -> IO ()
        reportOn title generator = samples 1000 generator >>= report title
    reportOn "genHExp" genHExp
    reportOn "genPluggedHExp" genPluggedHExp
    reportOn "genSomePluggedHExp" genSomePluggedHExp
    reportOn "genLinear" genLinear
    reportOn "genLinearDelimited" genLinearDelimited
    reportOn "genReachable" genReachable

-- | The name of a match result's outcome: partial, done or failed.
outcomeName :: IncResult Text Text -> Text
outcomeName IncPartial{} = "partial"
outcomeName IncDone{} = "done"
outcomeName IncFail{} = "failed"

-- | The name of the folds a match reads its holes with: a random fold on
-- some empty hole, or only delimited folds.
foldsName :: MatchRun -> Text
foldsName run
    | runHasRandomFold run = "random fold"
    | otherwise = "delimited only"

-- | The name of the number of pieces a match's input is fed in.
piecesName :: MatchRun -> Text
piecesName run = case length (runPieces run) of
    0 -> "0"
    1 -> "1"
    2 -> "2"
    _ -> "3+"

-- | The name of where a match's input comes from.
inputName :: MatchRun -> Text
inputName run = case runInputSource run of
    InputFromRendering -> "rendering"
    InputAnyText -> "any text"

-- | The name of a view of a match result.
viewKindName :: ViewKind -> Text
viewKindName SchemaView = "schema"
viewKindName PrefixView = "prefix"

-- | Reports on 1000 samples of 'genWithViews', the generator of the
-- normal-form properties: the share from the matcher; of those, each
-- outcome, choice of folds, number of pieces, input source and view kind;
-- then the distribution over all expressions and over the matcher's
-- views.
views :: IO ()
views = do
    originsAndViews <- samples 1000 genWithViews
    let
        -- The matcher's views, each with how it was made.
        matchedViews :: [(MatchedView, HExp Text Text)]
        matchedViews =
            [ (matchedView, expression)
            | (Matched matchedView, expression) <- originsAndViews
            ]

        -- The shares of the matcher's views with each name, in the
        -- order the names are given.
        sharesBy :: (MatchedView -> Text) -> [Text] -> Text
        sharesBy nameOf names =
            DT.unwords
                [ name <> ":" <> percentOf (named name) (length matchedViews)
                | name <- names
                ]
          where
            -- How many of the matcher's views have the name.
            named :: Text -> Int
            named name =
                length (filter ((== name) . nameOf . fst) matchedViews)
    DTIO.putStrLn "== genWithViews"
    reportLine
        "from the matcher"
        (percentOf (length matchedViews) (length originsAndViews))
    reportLine
        "outcome"
        (sharesBy (outcomeName . matchedResult) ["partial", "done", "failed"])
    reportLine
        "folds"
        ( sharesBy
            (foldsName . matchedRun)
            ["random fold", "delimited only"]
        )
    reportLine
        "pieces"
        (sharesBy (piecesName . matchedRun) ["0", "1", "2", "3+"])
    reportLine
        "input"
        (sharesBy (inputName . matchedRun) ["rendering", "any text"])
    reportLine
        "view kind"
        ( sharesBy
            (viewKindName . matchedKind)
            (map viewKindName [SchemaView, PrefixView])
        )
    report "all expressions" (map snd originsAndViews)
    report "matcher views" (map snd matchedViews)
